# How a Lean kernel works

A proof in Lean is a term, and the proposition it proves is the term's
type. Lean's *kernel* is the small part that checks this: given a term and
a type, does the term have that type? Tactics, notation and the elaborator
only build terms; if they have bugs, the kernel still says no. What
follows builds one such kernel, cxxlean, in the order it was written: from
how to write down a variable, to a checker that gives the right answers,
though slowly and using a lot of memory. [changelog.md](changelog.md)
picks up from there: what was changed to make it fast and small, and why.

Each part starts from a small example, worked by hand the way the kernel
works it. The questions marked *You might ask* are ones that came up while
cxxlean was being written.

## 1. Three questions

Here is a definition and a theorem about it:

```lean
def twice (f : List Nat → List Nat) (x : List Nat) : List Nat :=
  f (f x)

theorem t : twice (List.cons 1) (twice (List.cons 2) []) = [1, 1, 2, 2] :=
  rfl
```

To accept `t`, the kernel asks three kinds of question, and everything
else in this document is one of them. Write `L` for the left side,
`twice (List.cons 1) (twice (List.cons 2) [])`.

**infer: what is the type of this term?** In full, the proof is `@rfl
(List Nat) L`, and its type is `L = L`: `rfl` proves that a term equals
itself. To find it, infer goes through the term; for each function applied
to an argument, it finds the type of the function, then the type of the
argument, and checks that the second is what the first asks for. Each of
those is infer again, so it goes all the way down:

```
infer(@rfl (List Nat) L)
  infer(rfl): {α : Type} → {a : α} → a = a
  infer(List Nat): Type ✓
  infer(L)
    infer(twice): (List Nat → List Nat) → List Nat → List Nat
    infer(List.cons 1): List Nat → List Nat ✓
    infer(twice (List.cons 2) []): List Nat ✓
    = List Nat ✓
  = L = L
```

It finds the type of every subterm, but computes none: infer never finds
out what `L` *is*.

**whnf: what is this term, at its head, once computed?**

```
twice (List.cons 1) (twice (List.cons 2) [])
  -- unfold twice
(fun f x => f (f x)) (List.cons 1) (twice (List.cons 2) [])
  -- put the arguments in
List.cons 1 (List.cons 1 (twice (List.cons 2) []))
  -- List.cons is a constructor: stop
```

This is *weak head normal form*: only the head, the function at the front,
is computed, as far as it will go. Here it stops at a constructor; it
would also stop at a variable or an `axiom`, which have nothing to unfold.
The inner `twice (List.cons 2) []` is left as it was. whnf has found out
that `L` is a `List.cons` with first element `1`, and nothing more.

**def eq: are these two terms the same, once computed?** The theorem says
the type of `rfl` is `L = [1, 1, 2, 2]`; infer found `L = L`. The kernel
compares the two. Where they differ, `L` against `[1, 1, 2, 2]`, it
computes the head of `L` as whnf would, compares the heads (both
`List.cons`), and goes into the arguments: `1` against `1`, then the rest
of the list against the rest. The inner `twice` is unfolded only when the
comparison reaches it.

So: **whnf computes the head of a term. def eq decides how much to
compute, goes into the arguments, and has a few rules of its own that make
two terms equal without computing. infer finds types, and calls def eq
whenever two of them must agree.** Each part below says which of the three
it is about. Mixing them up is the commonest way to get lost.

## 2. Writing down a term

### Names get in the way

These two functions are the same function:

```lean
fun x => x
fun y => y
```

A checker that compares terms should see them as equal, but they are
written differently. Worse, names go wrong when you substitute. Take

```lean
fun x => fun y => x
```

a function that takes `x` and returns the constant function "always `x`".
Apply it to `y`, some variable that happens to be called `y` too. Putting
`y` in for `x`, naively, gives `fun y => y`: the identity. The outer `y` has
been *captured* by the inner binder. The right answer is "the function
that always returns the outer `y`", and to write it you would have to
rename the inner `y` first.

### Count binders instead

The fix, due to de Bruijn, is to drop names from bound variables
altogether. A variable is written as a number: how many binders you cross,
going outwards, before you reach the one that bound it.

```
fun x => x                 fun => #0
fun x => fun y => x        fun => fun => #1
fun x => fun y => y        fun => fun => #0
```

In the second line, `x` sits under two binders; its own is one further
out than the nearest, so it is `#1`. Now `fun x => x` and `fun y => y` are
both `fun => #0`: equal terms are equal text. And there is nothing to
capture, because there are no names.

A number like `#1` is a *bound variable*, a `BVar` in the kernel. The
binder keeps the name only so that Lean can print the term back to you.

### What the kernel reads

Lean hands the kernel a whole library in one file that
[lean4export](https://github.com/leanprover/lean4export) writes. Here is a
small definition, and the lines of its export that make it up:

```lean
def two : Nat := Nat.succ (Nat.succ Nat.zero)
```

```
 1: {"const": "Nat"}
 6: {"const": "Nat.zero"}
11: {"const": "Nat.succ"}
36: {"app": {"fn": 11, "arg": 6}}
37: {"app": {"fn": 11, "arg": 36}}
    {"def": {"name": "two", "type": 1, "value": 37}}
```

Each line is one node, with its number in front. (A sketch of the real
lines: there the number is a field of the line, names are numbered too,
and the lines in between declare `Nat` itself, which `two` uses.)

A node refers to its children by number, and a child always comes before
its parent. A subterm used twice is written once: both App nodes point at
node 11, `Nat.succ`. As a tree, the value of `two` is

```
37 App
 ├─ 11 Nat.succ
 └─ 36 App
     ├─ 11 Nat.succ
     └─ 6  Nat.zero
```

and its type is node 1, `Nat`.

### Nodes in a table

cxxlean keeps the nodes as they are. All of them live in one array, and a
term is the index of its root node in that array: an `Idx`, a 32-bit
number. Node 37 in the file is entry 37 in the array. Making a new term
means adding a node at the end and getting its index back; a node never
changes after it is made.

The children of a node are read through functions named as in the
official kernel (`src/expr.hpp`):

```cpp
x_.app_fn(e)          // f, for e = f a
x_.app_arg(e)         // a
x_.binding_domain(e)  // A, for e = fun (x : A) => b
x_.binding_body(e)    // b
```

## 3. Constants

### What a declaration records

```lean
def two : Nat := Nat.succ (Nat.succ Nat.zero)
axiom k : List Nat → List Nat
```

```
         name   type                  value
def      two    Nat                   Nat.succ (Nat.succ Nat.zero)
axiom    k      List Nat → List Nat   (none)
```

A theorem is like a def. An axiom has no value: that is why whnf is stuck
on it. cxxlean keeps each declaration as a `Decl` (`src/export.hpp`):

```cpp
struct Decl {
  DeclKind kind;             // Def, Thm, Axiom, ...
  Idx name;
  std::vector<Idx> lparams;  // universe parameters, below
  Idx type;
  Idx value;                 // Def, Thm only
  // ... more for inductive types, later
};
```

### infer of a constant

**infer.** A constant is a name; its type is in its declaration.

```
infer(two)
  find_decl(two) ─▶ Decl { name two, type Nat, ... }
  = Nat
```

```cpp
// src/typecheck.cpp, simplified
Idx TypeChecker::infer_const(Idx e) {
  const Decl* d = find_decl(x_.const_name(e));
  if (!d) throw KernelError("unknown constant");
  return x_.instantiate_lparams(d->type, d->lparams,
                                x_.const_levels(e), lv_);
}
```

The real function also checks that the constant is given as many universe
levels as it has parameters, and that it is declared before the
declaration being checked, so nothing can use itself or a later one.
`instantiate_lparams` is next.

### Universe parameters

The example from here on, the identity function:

```lean
def idd.{u} {α : Sort u} (a : α) : α := a

#check @idd.{0}   -- ∀ {α : Prop}, α → α
#check @idd.{1}   -- {α : Type} → α → α
```

`u` is a *universe parameter*: one `idd` for every `Sort u`. A use names
the level, and infer puts it in (`instantiate_lparams`):

```
declared:  idd.{u} : {α : Sort u} → α → α
used:      idd.{1}
                        u := 1
type:      {α : Sort 1} → α → α  =  {α : Type} → α → α
```

(`Sort 0` is `Prop`, `Sort 1` is `Type`; §6.)

Why put it in? Because the type is about to be compared with others.
Leave it as declared, and the first argument already fails:

```
infer(@idd.{1} Nat)
  infer(idd.{1}) = {α : Sort u} → α → α     -- as declared
  argument Nat : Type, which is Sort 1
  the Pi wants Sort u
  Sort 1 ≡ Sort u?   no: u is a parameter, not 1
```

In the declaration, `u` stands for any level. In this use it is 1, and
the type has to say so: `{α : Sort 1} → α → α`, and then `Nat` fits.
The same holds for a level computed from parameters. `Prod.{u, v}` makes
a type in `Type (max u v)`; used as `Prod.{0, 1}`, that is `Type (max 0
1)`, and to compare it with anything the kernel must work out that
`max 0 1` is `1`.

*You might ask: `List.{u}` and `Prod.{u, v}` both have a `u`; the same
one?* No: a parameter belongs to its declaration, like a function's
argument name.

### instantiate_lparams, by hand

A level can sit in two kinds of node: a `Sort`, and a constant used at
some level, like `List.{u}`. `instantiate_lparams` walks the term and
changes those two; every other node is rebuilt only if one of its
children changed. Take `List.length` (Lean names its parameter `u_1`):

```lean
#check @List.length.{u}   -- {α : Type u} → List.{u} α → Nat
#check @List.length.{0}   -- {α : Type} → List.{0} α → Nat
```

```
before                     u := 0      after
Pi {α}                                 Pi {α}          new
 ├─ Sort (u+1)                          ├─ Sort 1      new
 └─ Pi                                  └─ Pi          new
     ├─ App                                 ├─ App     new
     │   ├─ List.{u}                        │   ├─ List.{0}  new
     │   └─ #0                              │   └─ #0  same node
     └─ Nat                                 └─ Nat     same node
```

`#0` and `Nat` hold no level, so they come back as the same index, and
the new tree shares them with the old one. A node changes when something
under it does: `List.{u}` changed, so the App above it, and the Pis above
that, are new nodes.

```cpp
// src/expr.cpp, simplified
Idx Exprs::instantiate_lparams_go(Idx e) {
  if (const Idx* r = lp_done_.find(e)) return *r;  // done before
  Idx r = e;
  switch (kind(e)) {
    case ExprKind::Sort: {               // Sort l: replace in l
      Idx l = levels.instantiate(sort_level(e), ps, us);
      if (l != sort_level(e)) r = sort(l);
      break;
    }
    case ExprKind::Const:                // c.{l₁ …}: in each lᵢ,
      // and a new Const if any of them changed
      break;
    case ExprKind::App: {
      Idx f = instantiate_lparams_go(app_fn(e));
      Idx a = instantiate_lparams_go(app_arg(e));
      if (f != app_fn(e) || a != app_arg(e)) r = app(f, a);
      break;
    }
    // Lam, Pi, ...: the same, child by child
    default: break;                      // bvars: no levels
  }
  lp_done_.insert(e, r);
  return r;
}
```

`lp_done_` remembers each node's result, so a subterm used in many places
is walked once.

Inside a level the walk is the same (`Levels::instantiate`): a parameter
becomes its level, and a `succ`, `max` or `imax` with a changed part is
rebuilt, simplified on the way:

```lean
#check @Prod.{u, v}   -- Type u → Type v → Type (max u v)
#check @Prod.{0, 1}   -- Type → Type 1 → Type 1
```

`max u v` at u = 0, v = 1 is rebuilt as `1`, not as `max 0 1`.

## 4. Going under a binder

### Lam is a value, Pi is its type

```lean
fun (a : Nat) => a     -- a function: a Lam
Nat → Nat              -- its type: a Pi
```

```
Lam                    Pi
 ├─ Nat   a's type      ├─ Nat   argument's type
 └─ #0    body          └─ Nat   result's type
```

Same shape: the argument's type, and a body. In a Pi, the body is the
type of the result, and it may use the argument. idd's value and type:

```lean
fun {α : Sort u} => fun (a : α) => a
{α : Sort u} → (a : α) → α
```

```
Lam {α}                Pi {α}
 ├─ Sort u              ├─ Sort u
 └─ Lam (a)             └─ Pi (a)
     ├─ #0   α              ├─ #0   α
     └─ #0   a              └─ #1   α
```

The last line: in the value the body is `a`, one binder out, `#0`; in the
type the result is `α`, two binders out, `#1`.

*You might ask: so idd's type is `Pi (Sort u) (Pi α α)`?* Yes:
`Pi (Sort u) (Pi #0 #1)`.

### A loose bvar has no type

**infer** of `fun (a : Nat) => Nat.succ a` needs the type of the body:

```
Nat.succ #0        -- #0: which binder? what type?
```

Cut off from its binder, `#0` is *loose*: its type was on the binder.
There are two ways to give it one.

### Way 1: keep the numbers

Keep a stack of the binder types, and read `#n` as "the entry n from the
top". By hand, on idd's value:

```
looking at                       stack, top first
fun {α} => fun (a : #0) => #0
  push α                         α : Sort u
fun (a : #0) => #0
  push a                         a : #0,  α : Sort u
#0
  top entry: a : #0
```

So `#0 : #0`? No. That `#0` was written at a's binder, where α is the
nearest binder. At the body, a's binder is nearer, and α is `#1`:

```
a : #0        written one binder out
a : #1        read here: every loose bvar + 1
```

Every lookup has to count how far down it is, and shift every loose bvar
of the type by that much. So does every type carried from one depth to
another, to be compared or put in a result. A shift too few, and `#1`
points at a different variable: no error, just a wrong answer.

### Way 2: give the variable a name

Replace `#0` once, on the way in, by a *free variable* (`FVar`): a name,
whose type goes in a table, the *local context*.

```
looking at                       local context
fun {α} => fun (a : #0) => #0
  #0 := FVar α                   α : Sort u
fun (a : α) => #0
  #0 := FVar a                   α : Sort u,  a : α
a
  look up a: α
```

No counting: `a` is `a` at every depth, and so is `α`. A term with no
loose bvars means the same wherever it is, so it can be compared,
remembered and put anywhere as it is.

The price is one walk over the body per binder, to put the FVar in
(`instantiate`, `src/expr.cpp`), and one more at the end to take it out
again (`abstract`), when a binder goes back around the result:

```
fun (a : Nat) => Nat.succ #0
      │ instantiate: #0 := FVar a     context: a : Nat
      ▼
Nat.succ a
      │ abstract a
      ▼
Nat.succ #0
```

`push_local` makes the FVar and its entry in the context. This is the
*locally nameless* way: bound variables are numbers, free ones are names.
The official kernel works this way, and so does `intro a` in a tactic
proof: the goal loses its `∀ a : Nat`, and `a : Nat` is listed above it.

### By hand: infer of idd's value

```cpp
// src/typecheck.cpp, simplified
Idx TypeChecker::infer_lambda(Idx e) {
  std::vector<Idx> xs;               // FVars, outermost first
  while (x_.kind(e) == ExprKind::Lam) {
    Idx d = instantiate(x_.binding_domain(e), xs);
    xs.push_back(x_.push_local(d));  // new FVar of type d
    e = x_.binding_body(e);
  }
  Idx b = instantiate(e, xs);
  return x_.mk_pi(xs, infer(b));     // abstract xs, wrap in Pis
}
```

```
term                               local context
fun {α : Sort u} => fun (a : #0) => #0
  α := push_local(Sort u)          α : Sort u
fun (a : α) => #0
  a := push_local(α)               α : Sort u, a : α
a
  infer(a) = α                     (looked up)
mk_pi [α, a] α
  = {α : Sort u} → (a : α) → α
```

That is idd's declared type, so `idd` checks: infer the value, compare
with the declared type.

## 5. Applying a function

### The rule

```
f : (x : A) → B     a : A
─────────────────────────
f a : B, with a put in for x
```

When B does not use x, that is just "a function from A to B, given an A,
gives a B":

```
Nat.succ          : Nat → Nat
Nat.succ Nat.zero : Nat
```

When B does use x, the argument shows up in the result type:

```
@idd.{1}         : {α : Type} → α → α
@idd.{1} Nat     : (α → α) with Nat for α  =  Nat → Nat
```

### By hand: idd applied

`@idd.{1} Nat Nat.zero` is two App nodes. infer works bottom-up, each
node's type from its children's:

```
App                       : Nat
 ├─ App                   : Nat → Nat
 │   ├─ idd.{1}           : {α : Type} → α → α
 │   └─ Nat               : Type          ✓ wanted Type
 └─ Nat.zero              : Nat           ✓ wanted Nat
```

```cpp
// src/typecheck.cpp, simplified
Idx TypeChecker::infer_app(Idx e) {
  Idx f_type = ensure_pi(infer(x_.app_fn(e)));  // (x : A) → B
  Idx a_type = infer(x_.app_arg(e));
  if (!is_def_eq(a_type, x_.binding_domain(f_type)))  // a : A?
    throw KernelError("application type mismatch");
  return x_.instantiate(x_.binding_body(f_type),      // B, a for x
                        x_.app_arg(e));
}
```

The ✓s are the `is_def_eq` calls. Here instantiate puts in the argument
itself, `Nat`, not an FVar.

*You might ask: does infer always look at the argument?* When checking,
yes. When the kernel only needs the type of a term it has already
checked, it skips `a_type` and the comparison (`infer_only`).

### When the function's type is not a Pi yet

```lean
def Endo := List Nat → List Nat
axiom e : Endo
#check e []   -- List Nat
```

```
infer(e)               = Endo        -- a constant, not a Pi
ensure_pi: whnf(Endo)  = List Nat → List Nat
then as above          : List Nat
```

`ensure_pi` is where infer calls whnf: it needs a Pi, and has something
that may compute to one.

## 6. What type is a type?

### The ladder

`5 : Nat`. What is the type of `Nat`? Every term has a type, so types
have types too:

```lean
#check Nat    -- Type
#check Type   -- Type 1
#check Prop   -- Type
```

The ladder does not stop at `Type : Type`: a type of all types makes a
contradiction (Girard's paradox), so each rung needs one above it. In
the kernel these are all one kind of node, `Sort u`, with a *universe
level* u: `Prop` is `Sort 0`, `Type` is `Sort 1`, `Type 1` is `Sort 2`.

**infer** of a Sort is one line:

```
Sort u  :  Sort (u+1)
```

### Where a Pi lives

**infer** of a Pi: which rung is `α → α` on? Lean's answers:

```lean
#check (Nat → Nat)                  -- Type
#check (Nat → Type)                 -- Type 1
#check ({α : Type} → α → α)         -- Type 1
#check (∀ {α : Prop}, α → α)        -- Prop
```

The first three take the higher of the two rungs: a function from `Nat`
(in `Type`) to `Type` (in `Type 1`) sits in `Type 1`. Any lower, and a
type built from `Type` would live in `Type`: `Type : Type` again, in
disguise.

The last one does not. It takes every proposition `α`, and `Prop` itself
lives in `Type`, yet the whole type is a `Prop`. That is on purpose: `∀ {α
: Prop}, α → α` is a statement, "every proposition implies itself", and a
statement should be a proposition, whatever it talks about. So the rule
has an exception: when the result is a proposition, so is the function
type. This makes Prop *impredicative*: a proposition can quantify over all
propositions, itself among them.

The rule, for `(x : A) → B` with `A : Sort u` and `B : Sort v`, is
`Sort (imax u v)` (`infer_pi`). `imax u v` is the larger of the two,
except that it is 0 when v is 0.

### By hand: the type of idd's type

**infer** of idd's type, `{α : Sort u} → (a : α) → α`. Two binders, so two
imaxes, one per binder: each weighs where that binder's argument type
lives against where the rest lives.

```
1. α : Sort u. Its type, Sort u,
   lives in Sort (u+1).
2. Inner Pi (a : α) → α:
   the argument's type α lives in Sort u,
   the result α lives in Sort u.
   It lives in Sort (imax u u).
3. Outer Pi:
   Sort (imax (u+1) (imax u u))
```

At u = 1: `imax 2 (imax 1 1)` = `max 2 1` = 2, so `{α : Type} → α → α`
lives in `Type 1`. At u = 0: `imax 1 (imax 0 0)` = `imax 1 0` = 0, so `∀
{α : Prop}, α → α` is a `Prop`. Both match what Lean said. With `max` in
place of `imax`, the second would be `max 1 0` = 1, a `Type`, and you
could not state it as a theorem.

*You might ask: is this a rule someone chose?* Yes: it is a rule of Lean's
type theory, not something the kernel derives. The choices are
constrained: `max` because a Pi must sit no lower than its parts, and the
exception for Prop because statements should be propositions. The rules
together cannot prove `False`; that is a theorem about the theory, proved
outside Lean from set theory (with a little more than ZFC: one
inaccessible cardinal per universe level).

### Comparing levels

**def eq** on Sorts compares their levels. The same level can be written
many ways:

```lean
example : Sort (imax 1 0) = Prop := rfl
example : Sort (max 1 1) = Type := rfl
```

`imax 1 0` is 0 and `max 1 1` is 1, but neither is written that way. So
the kernel brings both sides to a normal form before comparing
(`normalize`, `src/level.cpp`). For a level made of maxes: flatten the
nested maxes into a list of terms, each a `base + k`; sort them; and drop
any term covered by a larger one with the same base. For example,

```
max (max u v) (max (u+1) (v+1))
  terms: u, v, u+1, v+1
  u is covered by u+1, v by v+1
  = max (u+1) (v+1)
```

Two levels are equal when their normal forms are the same tree
(`is_equivalent`).

This is not complete: `max (imax u v) v` and `imax u v` are equal for every
u and v (try v = 0, then v ≠ 0), but their normal forms differ. That errs
on the safe side. A checker that misses an equality rejects a good proof;
it never accepts a bad one.

## 7. whnf

### By hand

**whnf** of `@idd _ twice (List.cons 1) []`: idd applied to `twice`,
and the result applied to two more arguments.

```
@idd _ twice (List.cons 1) []
  head idd: a definition. Unfold it:
(fun {α} a => a) _ twice (List.cons 1) []
  head a fun: beta, two arguments at once:
twice (List.cons 1) []
  head twice: a definition. Unfold it:
(fun f x => f (f x)) (List.cons 1) []
  head a fun: beta:
List.cons 1 (List.cons 1 [])
  head List.cons: a constructor. Stop.
```

Two kinds of step take turns:

```
delta  a definition at the head unfolds to its value
       two  ⇒  Nat.succ (Nat.succ Nat.zero)

beta   a fun at the head takes its arguments
       (fun x => Nat.succ x) Nat.zero  ⇒  Nat.succ Nat.zero
```

The arguments are never looked at: `twice` went in as it was, and was
only unfolded once it reached the head.

### The code: two functions

```cpp
// src/whnf.cpp, simplified
Idx TypeChecker::whnf(Idx e) {
  while (true) {
    e = whnf_core(e);                 // everything but unfolding
    Idx next = unfold_definition(e);  // one unfolding
    if (next == kNone) return e;      // nothing to unfold: done
    e = next;
  }
}

Idx TypeChecker::whnf_core(Idx e) {
  if (x_.kind(e) != ExprKind::App) return e;  // (let, proj: below)
  Idx f0 = x_.get_app_fn(e);          // the head
  auto args = x_.get_app_args(e);
  Idx f = whnf_core(f0);              // the head first
  if (x_.kind(f) == ExprKind::Lam)    // beta
    return whnf_core(beta(f, args));
  if (f == f0) return e;              // the head did not move
  return whnf_core(x_.mk_app(f, args));
}
```

`whnf_core` does every rule but unfolding; `whnf` adds one unfolding at
a time. They are kept apart because def eq wants to unfold one
definition, compare, and only then unfold the next (§1).

*You might ask: when `f == f0`, why not go on?* Because nothing else can
change. whnf_core only ever changes the head; if the head is the same,
and not a `fun`, the term is the same. Going on would only look at the
arguments, and whnf never does.

When does the head move without becoming a `fun`? When it is a `let`, or
a projection: both have rules of their own in whnf_core (zeta, proj).
With `(let g := twice; g) (List.cons 1) []`, the head becomes `twice`,
and the term is rebuilt around it.

### What unfolds

```cpp
// src/whnf.cpp, simplified
Idx TypeChecker::unfold_definition(Idx e) {
  if (x_.kind(e) == ExprKind::App) {    // f a: unfold f, keep a
    Idx f = unfold_definition(x_.app_fn(e));
    return f == kNone ? kNone : x_.app(f, x_.app_arg(e));
  }
  const Decl* d = is_delta(e);          // a def or theorem constant
  if (!d) return kNone;
  return x_.instantiate_lparams(d->value, d->lparams,
                                x_.const_levels(e), lv_);
}
```

Only a constant at the head, and only a `def` or a `theorem`: they have a
value. `instantiate_lparams` again (§3): `idd.{1}` unfolds to idd's
value with u := 1. What does not unfold, and so stops whnf:

```
axiom k           no value
opaque o          a value, promised never to be unfolded
Nat, List.cons    inductive types and constructors: no value
x                 a variable
Sort, Pi, fun     already as computed as they get
```

*You might ask: what is `MData` in the code?* Metadata the elaborator
puts around a term, for its own use. The kernel ignores it: whnf, infer
and def eq all look straight through it.

*You might ask: infer and whnf both walk a term and return a term; what
keeps them apart?* What they return. infer returns the type of the
term, and never unfolds anything, except to find a Pi (§5). whnf returns
the same term, computed at the head, and never asks for a type.

## 8. def eq

### Four steps, every time

**def eq** does not know in advance where the work is. Every comparison,
of whole terms or of two arguments deep inside, runs the same four steps
(`is_def_eq_core`, `src/defeq.cpp`):

```
t ≡ s ?
1. quick: the same term?                 → equal
   both Sorts? compare the levels (§6)
   both fun, or both Pi? compare the
   parts (below)
2. whnf_core both sides: beta and the like,
   no unfolding
3. unfold a definition at a head, one
   step, and go back to 1; until neither
   head unfolds
4. compare the heads, then the arguments
   pair by pair, each by these four steps
```

### By hand

`L ≡ [1, 1, 2, 2]` from §1, with `[1, 1, 2, 2]` written out as
`List.cons 1 (List.cons 1 (List.cons 2 (List.cons 2 [])))`. (`List.cons`
also takes the element type, `Nat`, as an argument Lean does not show.)

```
L ≡ [1, 1, 2, 2]
  1. not the same
  2. no change: twice is a constant
  3. twice unfolds, List.cons does not:
       L ⇒ List.cons 1 (List.cons 1 (twice ...))
     1. not the same; neither head unfolds now
  4. heads: List.cons ≡ List.cons   1. same
     Nat ≡ Nat                      1. same
     1 ≡ 1                          1. same
     third pair:

List.cons 1 (twice ...) ≡ List.cons 1 (List.cons 2 ...)
  1.–3. not the same; no change; no unfolding
  4. Nat, 1: same; third pair:

twice (List.cons 2) [] ≡ List.cons 2 (List.cons 2 [])
  1.–2. not the same; no change
  3. twice unfolds:
       ⇒ List.cons 2 (List.cons 2 [])
     1. the same. Equal.
```

`1 ≡ 1` costs nothing: step 1 answers it. `twice` is unfolded only
because step 3 looks at the heads every time, and finds a definition
there.

### Which side to unfold

When both heads are definitions, step 3 picks one. Every definition has
a *height*: one more than the highest definition in its value. The higher
one is unfolded first: it is built on the other, so unfolding it brings
the two sides to the same definitions.

```lean
def addTwo (x : List Nat) : List Nat := twice (List.cons 0) x
-- height: twice 1, addTwo 2
```

```
addTwo [] ≡ twice (List.cons 0) []
  3. addTwo is higher: unfold it
     ⇒ twice (List.cons 0) []
     1. the same. Equal, and twice never unfolded.
```

Unfolding `twice` on the right first would have computed both sides to
the end. (An `abbrev` is unfolded before anything else; a theorem, and
anything marked opaque to unfolding, last.)

When both heads are the *same* definition, step 3 first tries the
arguments, without unfolding:

```lean
def const0 (n : Nat) : Nat := 0
```

```
twice f x ≡ twice f x'      f ≡ f, x ≡ x'? if so: equal,
                            twice not unfolded
const0 1 ≡ const0 2         1 ≡ 2? no. But that does not
                            make them different: unfold,
                            0 ≡ 0, equal
```

Arguments that differ do not make the terms differ. So "equal" can come
early, but "different" only once every way to make them equal has failed.

### The rules, with an example each

The four steps put the rules to work. The full list:

```
computing (whnf does these)
  beta    (fun x => Nat.succ x) Nat.zero ≡ Nat.succ Nat.zero
  delta   two ≡ Nat.succ (Nat.succ Nat.zero)
  zeta    (let x := Nat.zero; Nat.succ x) ≡ Nat.succ Nat.zero
  iota    a recursor meets a constructor (later)

equal without computing (only def eq)
  eta     (fun x => Nat.succ x) ≡ Nat.succ
  proof irrelevance
          h₁ ≡ h₂, for any h₁ h₂ : p, p a Prop
  (two more, structure eta and unit eta,
   come with structures)

comparing
  congruence  f a ≡ g b, if f ≡ g and a ≡ b (step 4)
  binders     fun (x : A) => b ≡ fun (x : A') => b',
              if A ≡ A' and b ≡ b' (step 1)
```

The second group is what def eq has on top of whnf: computed to the end,
the two sides still differ, and a rule says they are equal anyway.

### By hand: eta

`fun x => Nat.succ x ≡ Nat.succ`:

```
1. not the same; a fun and a constant
2. no change
3. nothing to unfold (Nat.succ is a constructor)
4. heads differ. Last rules: eta.
   Make the constant a fun:
     Nat.succ  ⇒  fun x => Nat.succ x
   both fun: binders (step 1):
     domains   Nat ≡ Nat        same
     bodies, with a new FVar x in both:
       Nat.succ x ≡ Nat.succ x  same
   Equal.
```

The binder rule is §4 again: to compare two bodies, put the same FVar in
both, then compare what comes out.

### By hand: proof irrelevance

```lean
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := Eq.refl 1
```

```
a ≡ b
  infer(a) = 1 = 1, a Prop: a and b are proofs
  infer(b) = 1 = 1          same proposition
  Equal, without looking at the proofs.
```

This rule needs types, so here def eq calls infer. It is also why a
theorem is unfolded last: its proof hardly ever matters.

*You might ask: does def eq remember what it found?* Yes. A pair found
equal is not compared again (`eqv_success_`), and neither is a pair of
arguments that failed in step 3 (`eqv_failure_`).

## 9. Checking a declaration

### By hand: t

Back to §1. Accepting `t` takes four checks, each one of the three
questions:

```
theorem t : L = [1, 1, 2, 2] := rfl

1. infer(L = [1, 1, 2, 2]) = Prop     the type is a type ✓
2. Prop: a theorem must state a proposition ✓
3. infer(rfl) = L = L                  §1
4. L = L ≡ L = [1, 1, 2, 2]            def eq, §8 ✓
```

The code is about as short (`src/decl.cpp`, simplified):

```cpp
void TypeChecker::check_decl(uint32_t i) {
  const Decl& d = ex_.decls[i];
  visible_ = i;                       // only the declarations before it
  ensure_sort(check(d.type));         // 1. the type is a type
  if (d.kind == DeclKind::Thm && !is_prop(d.type))   // 2.
    throw KernelError("the type of a theorem must be a proposition");
  if (has_value(d))                   // def, theorem, opaque
    if (!is_def_eq(check(d.value), d.type))           // 3., 4.
      throw KernelError("the value's type does not match the declared type");
}
```

`check` is infer with every argument checked (§5): a declaration is
where nothing is known to be well typed yet.

```
axiom            1.
def, opaque      1. 3. 4.
theorem          1. 2. 3. 4.
inductive types  as a block, later
```

### File order

Each declaration sees only the ones before it (`visible_`, checked in
`infer_const`). An export can hold anything, so take one that says

```lean
def loop : Nat := loop
```

The value uses `loop`, which is not declared yet when `loop` is checked:
rejected, "unknown constant loop (declared later)". Without this, `def
bad : False := bad` would prove `False`. So there is no recursion in the
kernel's terms at all: Lean turns every recursive definition into one
that uses a recursor (later).

Universe levels are checked the same way: a declaration may only use its
own parameters. `idd.{u}` with a `Sort v` somewhere inside is rejected.

### The verdict

```
for each declaration, in file order:
  a rule fails       → reject the file (exit 1), now
  not supported yet  → note it, go on
end: anything noted  → decline (exit 2)
     otherwise       → accept (exit 0)
```

cxxlean does not stop at a declaration it cannot check yet: a later one
may still be wrong, and a wrong file must be rejected (`src/main.cpp`).
What is not supported: `unsafe` and `partial` declarations. They are for
programs, not proofs (`unsafe def loop : False := loop` is fine in Lean),
a safe declaration may not use them, and Lean's exporter leaves them out
unless asked.

## 10. Inductive types

### Universes are lists

§6 again, said another way. A universe is a list of its members:

```
Prop:    True, False, 1 = 1, …
Type:    Nat, Bool, List Nat, Nat → Nat, …
Type 1:  Type, Nat → Type, List Type, …
```

`A : Sort k` says A is in the list of `Sort k`. `Type` is not in its own
list; it is in the list of `Type 1`: `Sort k : Sort (k+1)`.

### An inductive type adds to a list

```lean
inductive Nat : Type
  | zero : Nat
  | succ : Nat → Nat
```

This adds `Nat` to the list of `Type`, with two constructors and a
recursor, `Nat.rec` (§11). The values of `Nat` are exactly what the
constructors build: `zero`, `succ zero`, … What a constructor takes is
what its values hold, its *fields*: `succ` has one, a `Nat`; `zero` has
none.

The export gives the type, its constructors and its recursor together, as
one *block*. The kernel checks them together, when the block comes up in
the file (`src/inductive.cpp`).

### What a field may be

For `inductive I : Type`, each field must be in `Type`'s list or a lower
one:

```
field               its type is in   for I : Type
(n : Nat)           Type             ✓
(f : Nat → Nat)     Type             ✓
(xs : List Bool)    Type             ✓
(g : Bool → Type)   Type 1           ✗
(β : Type)          Type 1           ✗
```

**infer** finds the list: the type of the field's type. By hand, for
`(β : Type)`:

```
infer(Type) = Type 1       β's type lives in Type 1
Type 1 ≤ Type ?            no: rejected
```

Lean says the same:

```lean
inductive I : Type
  | mk : (β : Type) → I
-- Invalid universe level in constructor `I.mk`: Parameter `β`
-- has type Type at universe level 2, which is not less than or
-- equal to the inductive type's resulting universe level 1
```

Why: a value of `I` could hold any member of `Type`'s list, `I` itself
among them, and a list that holds itself is Girard's paradox again. A
field that is itself a type forces `I` up to `Type 1`.

*You might ask: where is the "+1" in this rule?* In `Sort k : Sort (k+1)`.
`β : Type` is fine for `β`; the question is where the field's type lives,
and `Type` lives one up, in `Type 1`.

A proposition (`I : Prop`) may have fields of any type: Prop is
impredicative, as with `imax` in §6.

### Parameters and indices

```lean
inductive List (α : Type) : Type
  | nil  : List α
  | cons : α → List α → List α

inductive Vec (α : Type) : Nat → Type
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n+1)

inductive Eq {α : Sort u} (a : α) : α → Prop
  | refl : Eq a a
```

Look at what each constructor returns:

```
             returns         α, a           the rest
List.nil     List α          as they are
List.cons    List α          as they are
Vec.nil      Vec α 0         as they are    0
Vec.cons     Vec α (n+1)     as they are    n+1
Eq.refl      Eq a a          as they are    a
```

The first binders are the same in every constructor: they are
*parameters*, fixed once, outside. The others vary: each constructor fills
them with a term of its own. They are *indices*. So `Vec α` is a whole
family of types at once, `Vec α 0`, `Vec α 1`, …, and each constructor
says which member it builds: `Vec α 0` has only `nil`, `Vec α 3` only
`cons`. `Eq a b` has a value only when `b` is `a`.

A parameter is not a field. In full,

```
List.cons : {α : Type} →            parameter
            α → List α →            fields
            List α
```

so `List` can stay in `Type` although `α : Type`: `α` is not held, it is
fixed outside.

*You might ask: so a binder is an index when the constructors start with
the same arguments?* The other way round. The parameters are a prefix, the
same in every constructor's *result*; an index is a position the
constructors fill differently. `Eq`'s `a` is a parameter, and its index is
filled with `a` too, but that is `refl`'s own choice.

*You might ask: could everything be an index?* Yes, Lean allows `inductive
Eq' : α → α → Prop | refl (a : α) : Eq' a a`. But then `refl` has a field,
`a`, and Eq' loses a computation rule that Eq has (K, §11).

The kernel does not work out how many binders are parameters
(`numParams`). Lean decides it, and promotes a leading binder that no
constructor changes, even when written after the colon:

```lean
inductive L : Type → Type
  | nil  : L α
  | cons : α → L α → L α
#print L   -- number of parameters: 1
```

The export states the number, and the kernel checks that it fits.

### By hand: checking Vec.cons

```
@Vec.cons : {α : Type} → {n : Nat} → α → Vec α n → Vec α (n + 1)
```

`check_constructors` walks down its Pis, one binder at a time:

```
binder          what         check
{α : Type}      parameter    the type's own α? ✓ (same FVar)
{n : Nat}       field        Nat in Type's list? ✓
(a : α)         field        α : Type ✓
(v : Vec α n)   field        in Type's list ✓; positive (below) ✓
Vec α (n + 1)   the result   a type of the block, α as it is ✓
```

The parameters are opened with the same FVars as the type's own, so
"the same α" is one comparison of FVars.

### Mutual types

```lean
mutual
inductive Ev : Nat → Prop
  | zero : Ev 0
  | succ : Od n → Ev (n+1)
inductive Od : Nat → Prop
  | succ : Ev n → Od (n+1)
end
```

Neither can come first, so they are one block. The types of a block share
their universe parameters, their parameters and their Sort; their indices
may differ.

*You might ask: what about a block with no way to start?*

```lean
mutual
inductive A : Type | mk : B → A
inductive B : Type | mk : A → B
end
```

Accepted. No value can ever be built, so A and B are empty, like
`False`. The kernel promises only that the values are exactly what the
constructors build.

### Positivity

A field may give out values of the type being declared, but never take one
in:

```lean
inductive Bad : Type
  | mk : (Bad → False) → Bad
-- (kernel) arg #1 of 'Bad.mk' has a non positive occurrence
-- of the datatypes being declared
```

If the kernel let it through:

```lean
def f : Bad → False := fun b => match b with | .mk g => g b
#check f (.mk f)   -- False
```

`f` takes a `Bad` apart and applies what it finds to the same `Bad`; so
`f (mk f)` is a proof of `False`. The rule: in the type of each field,
the type being declared may appear only at the far right.

```
field type          T appears        for inductive T
Nat → T             at the right     ✓
List Nat            not at all       ✓
T → False           left of an →     ✗
T → T               left of an →     ✗
Nat → T → T         left of an →     ✗
(T → Nat) → Nat     left of an →     ✗
```

The easy one to miss is the field's own arrow. In `mk : (Nat → T → T) →
T`, the arrow that matters is the one inside the field's type,
`Nat → T → T`: there `T` is left of an arrow.

## 11. Recursors

### The one way to use a value

Constructors build values of an inductive type; the recursor is the only
way to use one. A function by recursion and a proof by induction are both
applications of it:

```lean
def double (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 2) n

example : double 2 = 4 := rfl
```

```
@Nat.rec : {motive : Nat → Sort u}
  → motive Nat.zero                           -- the zero case
  → ((n : Nat) → motive n → motive (n + 1))   -- the succ case
  → (t : Nat) → motive t
```

The *motive* says what to build for each `t`: here `fun _ => Nat`, a
number for every number. When the motive goes into `Prop`, it states
something about `t`, and `Nat.rec` is induction. The two cases are *minor
premises*; `t` is the *major premise*. `ih` is the *induction hypothesis*:
the result for `n`, given to the case for `n + 1`.

### The recipe

Lean's exporter hands the kernel each recursor, but the kernel builds its
own and compares (below). Every recursor follows one recipe:

```
1. the parameters
2. the motive: indices → the type → Sort u
3. one minor premise per constructor:
   its fields, one IH per recursive field,
   then the motive at that constructor
4. the indices
5. the major premise
6. the result: the motive at 4. and 5.
```

On Nat, List and Vec, each adding something:

```
Nat.rec
  2. {motive : Nat → Sort u}
  3. motive zero
     (n : Nat) → motive n → motive (n + 1)
  5. (t : Nat)
  6. motive t

List.rec
  1. {α : Type}                                       parameter
  2. {motive : List α → Sort u}
  3. motive []
     (head : α) → (tail : List α) →
       motive tail → motive (head :: tail)            IH for tail only
  5. (t : List α)
  6. motive t

Vec.rec
  1. {α : Type}
  2. {motive : (n : Nat) → Vec α n → Sort u}          index in the motive
  3. motive 0 nil
     {n : Nat} → (a : α) → (v : Vec α n) →
       motive n v → motive (n + 1) (cons a v)
  4. {n : Nat}                                        index
  5. (t : Vec α n)
  6. motive n t
```

Where the motive needs an index, the minor premise copies it from the
constructor's result: `Vec.nil : Vec α 0`, so its case is `motive 0 nil`.
`head` gets no IH: it is an `α`, not a `List α`.

`Eq.rec` follows the same recipe. Its parameters are `α` and `a`, its
index the right side, and its one minor premise has no fields:

```
@Eq.rec : {α : Sort v} → {a : α}
  → {motive : (b : α) → a = b → Sort u}
  → motive a rfl
  → {b : α} → (t : a = b) → motive b t
```

To prove something about every `b` with `a = b`, prove it for `a`. This
is the rule called J.

### Mutual: all the motives

```
@Ev.rec : {motive_1 : (n : Nat) → Ev n → Prop}
  → {motive_2 : (n : Nat) → Od n → Prop}
  → motive_1 0 Ev.zero
  → ({n : Nat} → (h : Od n) → motive_2 n h → motive_1 (n + 1) (Ev.succ h))
  → ({n : Nat} → (h : Ev n) → motive_1 n h → motive_2 (n + 1) (Od.succ h))
  → {n : Nat} → (t : Ev n) → motive_1 n t
```

The case for `Ev.succ` has a field of type `Od n`, so its IH needs Od's
motive. So every recursor of a mutual block has all the motives and all
the minor premises; `Ev.rec` and `Od.rec` differ only in 4. to 6.

### A field that is a function

```lean
inductive Acc {α : Sort u} (r : α → α → Prop) : α → Prop
  | intro (x : α) (h : (y : α) → r y x → Acc r y) : Acc r x
```

The field `h` gives an `Acc r y` for every `y` below `x`. Its IH gives a
motive for each of them:

```
field  h  : (y : α) → r y x → Acc r y
IH        : (y : α) → (p : r y x) → motive y (h y p)
```

Same arguments, and the motive at what `h` gives back. For a plain field
like `tail : List α` there are no arguments, and the IH is `motive tail`.

### Into which Sort: large elimination

`Nat.rec`'s motive goes to any `Sort u`. Not every recursor's does:

```
@And.rec : {motive : a ∧ b → Sort u} → ...
@Or.rec  : {motive : a ∨ b → Prop}   → ...
```

Suppose `Or.rec` could build a `Bool`:

```lean
def which (t : a ∨ a) : Bool :=
  Or.rec (fun _ => true) (fun _ => false) t
```

Then `which (Or.inl h) = true` and `which (Or.inr h) = false`. But by
proof irrelevance (§8) `Or.inl h ≡ Or.inr h`, both proofs of `a ∨ a`. So
`true ≡ false`. A proof must not tell how it was made: which constructor,
or what data. So a proposition eliminates into any Sort only if

```
it is not in a mutual block,
it has at most one constructor, and
each field is a proof, or appears in the constructor's result
  (then the type already tells it)

any Sort:   And, True, False, Eq, Iff
Prop only:  Or, Exists (its witness is data), Ev, Od
```

The recursor then has one more universe parameter, `u`, than the type.

### K

A proposition is a *K target* when it is alone in its block, with one
constructor and no fields, like `Eq` and `True`. A proof of it can only be
that constructor, so its recursor may compute even on a proof that is not
yet written as the constructor (§12).

### Compare, do not trust

The export carries every recursor. One wrong rule, or one `Sort u` too
many in a type, and anything can be proved; so the kernel builds its own
from the recipe (`mk_rec_infos`, `declare_recursors`) and compares, node
by node up to binder names (`is_equal`, `src/inductive.cpp`).

## 12. iota: recursors compute

### The problem

```lean
def double : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.succ (Nat.succ ih))

example : double 2 = 4 := rfl
```

The kernel accepts this only if **whnf** can compute `double 2`. After
delta and beta it has `Nat.rec M 0 s 2`, where M is the motive and s the
succ case. The head is a recursor: it has no value to unfold. It needs a
rule of its own.

*You might ask: who turns a definition by pattern matching into
`Nat.rec`?* Lean's elaborator, before the kernel sees anything: an export
has no `match` and no recursion. For

```lean
def double : Nat → Nat
  | 0     => 0
  | n + 1 => Nat.succ (Nat.succ (double n))
```

`#print double` shows, cut down:

```
double = fun x => Nat.brecOn x double._f

double._f x f = match x with
  | 0      => 0
  | n.succ => succ (succ f.1)
```

The `match` becomes `Nat.casesOn`, a `Nat.rec` that ignores the IH. The
recursive call becomes `f.1`: `Nat.brecOn` builds, with `Nat.rec`, a
table `f` of the results for every smaller value (`f.1` for n, `f.2.1`
for n - 1, ...), so that a function like `fib`, which needs two earlier
results, has them both. The definition at the top is what remains with
the table taken out.

*And if the call is not on a field?*

```lean
def my : Nat → Nat
  | 0     => 0
  | n + 1 => Nat.succ (my (Nat.pred n))
```

The table holds the results for the fields, and `pred n` is not one. So
Lean proves `pred n < n + 1` and uses well-founded recursion:

```
my = WellFounded.Nat.fix (fun x => x)
  (fun a rec => match a with
    | 0      => 0
    | n.succ => succ (rec (pred n) proof))
```

`rec` makes the recursive call, and asks for a proof that its argument
is smaller. In Lean 4.35, `WellFounded.Nat.fix` runs on fuel: it recurses
with `Nat.rec` on `n + 1`, one step per call, so the kernel again
computes by iota. Lean marks `my` irreducible, and `rfl` fails in the
elaborator; with `unseal my in` or `by decide +kernel` the kernel gets
the term, and computes `my 3 = 2`.

### Where the rule comes from

Look at what the succ case is given, in the recursor's type:

```
s : (n : Nat) → motive n → motive (n + 1)
```

To build the result for `succ n`, the recursor has `s`, and `s` asks for
two things: `n`, and the result for `n`. The result for `n` is the same
recursor, one step down. So

```
Nat.rec M z s zero      ⇒  z
Nat.rec M z s (succ n)  ⇒  s n (Nat.rec M z s n)
```

Lean prints the same rules:

```lean
#print Nat.rec
-- Nat.rec zero succ Nat.zero ==> zero
-- Nat.rec zero succ n.succ   ==> succ n (Nat.rec zero succ n)
```

Every rule is made this way: the case gets the constructor's fields, and
for each IH a recursive call on that field. The type and the rules come
from the same lists (§11), so they agree. A rule is stored as a `fun` over
the parameters, motives and minor premises, then the constructor's fields:

```
fun motive z s n => s n (Nat.rec motive z s n)
```

### By hand

**whnf** of `double 2`:

```
double 2
  delta, beta:
Nat.rec M 0 s 2
  head Nat.rec, a recursor: iota.
  the major premise 2, as a constructor: succ 1
  the rule for succ, with M 0 s and the field 1:
(fun motive z s n => s n (Nat.rec motive z s n)) M 0 s 1
  beta:
s 1 (Nat.rec M 0 s 1)
  beta (s is fun _ ih => succ (succ ih)):
Nat.succ (Nat.succ (Nat.rec M 0 s 1))
  head Nat.succ, a constructor: stop.
```

def eq then compares that with `4`, which is `succ (succ 2)`: heads
equal, and `Nat.rec M 0 s 1 ≡ 2` goes the same way, down to
`Nat.rec M 0 s 0`, where the zero rule gives `0`.

*You might ask: is iota working out the motive?* No. The motive is an
argument, given like the others; infer already checked it. iota computes
a value: which case to take, and what to hand it.

### In the code

```
Nat.rec  M    0 s   2      (extra arguments)
         ↑    ↑↑↑   ↑
     motives minors major
```

`inductive_reduce_rec` (`src/whnf.cpp`) splits the arguments like this
(parameters first, and indices just before the major premise), puts the
major premise in whnf (a structure is taken apart by eta instead, below),
and if it is a constructor, applies that
constructor's rule to the parameters, motives and minors, then to the
constructor's fields, then to any extra arguments. Indices are dropped:
the constructor fixes them. whnf_core does the betas.

```cpp
// src/whnf.cpp, simplified
Idx TypeChecker::inductive_reduce_rec(Idx e) {
  const Decl* rec = /* the recursor at e's head */;
  auto args = x_.get_app_args(e);
  Idx major = args[major_idx];
  if (/* major's type is a structure */)
    major = /* S.mk major.1 … major.n */;  // eta, below
  else
    major = whnf(major);
  const RecRule* rule = /* rec's rule for major's constructor */;
  if (!rule) return kNone;                    // stuck
  Idx r = instantiate_lparams(rule->rhs, ...);
  for (i < params + motives + minors) r = app(r, args[i]);
  for (each field of major)           r = app(r, field);
  for (i > major_idx)                 r = app(r, args[i]);
  return r;                                   // whnf_core: beta
}
```

### When the major premise is not a constructor

To pick a rule, iota must know which constructor the major premise is.
It can be one of three things:

```
Nat.rec M z s (succ k)  a constructor:
                        take its rule
Nat.rec M z s (pred 3)  computes to one:
                        whnf gives succ 1
Nat.rec M z s n         a variable:
                        stuck
```

Stuck is right for `n`: it may be zero or a successor. Two rules can still
turn a major premise into a constructor without computing it:

**K** (§11). For `Eq`, a proof `h : 1 = 1` can only be `Eq.refl 1`, so
iota may use that in place of `h`:

```lean
example (h : 1 = 1) : @Eq.rec Nat 1 (fun _ _ => Nat) 5 1 h = 5 := rfl
```

**Structure eta.** A structure has one constructor, so a value `p` of a
structure type can only be that constructor applied to its fields: iota
may use `⟨p.1, p.2⟩` in place of `p`. (Nat has two constructors, and a
variable `n` could be either.)

```lean
example (p : Nat × Nat) :
    Prod.rec (motive := fun _ => Nat) (fun a _ => a) p = p.1 := rfl
```

### Eta before computing

A proof need not have a whnf. With `propext`, a proof can be built (from
Coquand's paradox) whose computation never ends; `tests/lean/EtaMajor.lean`
has one, `loopAcc`. Nobody computes proofs, except the kernel when a
recursor takes one apart:

```lean
def loopPair : Nat × Nat :=
  Acc.rec (motive := fun _ _ => Nat × Nat)
    (fun _ _ _ => (0, 0)) loopAcc

noncomputable def prodConst (p : Nat × Nat) :=
  Prod.rec (motive := fun _ => Nat)
    (fun _ _ => 1) p

-- the theorem: prodConst loopPair = 1
```

(`noncomputable` is for Lean's compiler, which makes code for `#eval`: it
cannot compile `Prod.rec` yet. The kernel ignores it.)

Computing `loopPair` first means computing its `Acc.rec`, which means
computing `loopAcc`, forever. Eta needs none of it:

```
Prod.rec M g loopPair
  eta: loopPair is a pair
Prod.rec M g (Prod.mk loopPair.1 loopPair.2)
  iota:
g loopPair.1 loopPair.2
  beta (g is fun _ _ => 1):
1
```

So when the major premise's type is a structure, iota uses eta at once
and does not compute the major premise. The answer is the same either
way, as eta is a rule of the theory (§8); what changes is whether the
kernel finds it.

*You might ask: why not leave every proof uncomputed?* The official
kernel is moving that way (lean4#15371): a major premise that is a proof
is not computed. But a proof that does compute to `Acc.intro` would then
leave `Acc.rec` stuck, and a true equation unproved. cxxlean still
computes proofs; it skips the computation only where eta makes it
unneeded.

**Propositions.** Structure eta applies to a proposition too, when its
recursor eliminates into any Sort (large elimination, §11), as `And`'s
does. `And.rec (fun _ _ => 1) h` is the number 1 for every proof `h` of
`True ∧ True`, and only eta sees that when `h` is a variable. Its fields
are proofs, so handing them out takes no data out of a proof. A
proposition that eliminates only into Prop is left alone: what its
recursor makes is a proof, and nothing needs it computed. Such a
recursor has no universe parameter of its own, which is how the kernel
tells.

## 13. Quotients

### The goal

Take a type and a rule for when two elements count as the same, and make
a new type in which they *are* the same. Parity: the naturals, with "same
remainder mod 2", give a type with two values.

```lean
def sameParity (a b : Nat) : Prop := a % 2 = b % 2
def Parity := Quot sameParity
```

An inductive type cannot say "`mk 1` and `mk 3` are the same value", so
`Quot` is built into the kernel. The export declares its four constants,
and the kernel checks that they are exactly its own (`src/quot.cpp`).

### Four constants and two rules

```
Quot      : (r : α → α → Prop) → Sort u          the type
Quot.mk   : (r) → (a : α) → Quot r                a's class
Quot.lift : (f : α → β)
          → (∀ a b, r a b → f a = f b)            f can't tell
          → Quot r → β                            related ones apart
Quot.ind  : (∀ a, β (Quot.mk r a))
          → ∀ q : Quot r, β q                     proofs
```

`Quot.lift` is the only way out, and needs a proof that `f` gives related
elements the same result. Without it, a function that takes the `1` or the
`3` back out would prove `1 = 3`, since `mk 1 = mk 3` (the library's axiom
`Quot.sound`). `Quot.ind` needs no such proof: its results are proofs, and
two proofs of one proposition are equal anyway.

Lift and ind compute when they meet `mk`, as a recursor does with a
constructor:

```
Quot.lift f h (Quot.mk r a)  ⇒  f a
Quot.ind  h   (Quot.mk r a)  ⇒  h a
```

### By hand

```lean
def isOdd : Parity → Bool :=
  Quot.lift (fun a => a % 2 == 1) (fun a b h => by simp [h])

example : isOdd (Quot.mk _ 3) = true := rfl
```

```
isOdd (Quot.mk _ 3)
  delta:
Quot.lift (fun a => a % 2 == 1) _ (Quot.mk _ 3)
  the lift rule:
(fun a => a % 2 == 1) 3
  beta, and computing 3 % 2 == 1:
true
```

Without the rule, `Quot.lift` would be as good as an axiom: nothing could
compute through it.

## 14. Literals

`5` is `succ (succ (succ (succ (succ zero))))`. Written that way, `2^64`
would not fit in memory, so a term may hold a *literal* instead: a
`NatLit` node with the digits, `5`. It means the same as the
constructors. A `StrLit`, `"abc"`, likewise means
`String.ofList ['a', 'b', 'c']`.

Every rule that looks for a constructor opens a literal one layer when it
needs to, and no further:

```
infer    5 : Nat
iota     Nat.rec … 5 sees succ 4, 4 still a literal (§12)
def eq   5 ≡ succ x   when 4 ≡ x
         0 ≡ Nat.zero
         two literals: by their digits
whnf     Nat.succ 4 is 5
```

That is enough to be right. It is not enough to be fast: computed this
way, `2^64 % 7` unfolds `Nat.pow` and `Nat.mod` layer by layer, and never
finishes. The official kernel computes Nat arithmetic on literals with
GMP; the changelog explains how cxxlean does that safely.

The rules mean something only if `Nat` is the type above. So before using
a literal, the kernel checks that `Nat`, `Nat.zero` and `Nat.succ` have
exactly that shape, as it checks `Eq` for `Quot`.

## 15. Nested inductive types

```lean
inductive Tree
  | node : List Tree → Tree
```

`Tree` occurs inside another inductive type, as `List`'s parameter. The
kernel knows mutual blocks only (§10). So it copies `List` for `Tree`,
with `α := Tree`, and checks the block

```lean
mutual
inductive Tree     | node : ListTree → Tree
inductive ListTree | nil  : ListTree
                   | cons : Tree → ListTree → ListTree
end
```

with the usual checks. The official kernel names the copy
(`_nested.List_1`), and once the block is checked, renames everything
back: `ListTree` to `List Tree`, `ListTree.cons` to `List.cons` at `Tree`.
The recursors then come out as Lean prints them, with two motives, the
second for `List Tree`:

```
@Tree.rec   : {motive_1 : Tree → Sort u}
  → {motive_2 : List Tree → Sort u}
  → ((a : List Tree) → motive_2 a → motive_1 (Tree.node a))
  → motive_2 []
  → ((head : Tree) → (tail : List Tree) →
       motive_1 head → motive_2 tail → motive_2 (head :: tail))
  → (t : Tree) → motive_1 t
@Tree.rec_1 : … the same … → (t : List Tree) → motive_2 t
```

A copy can contain more nesting: `List (Option T)` gives a copy of `List`
whose `cons` holds an `Option T`, which is copied in turn. Each `I args`
is copied only once, or the scan would never end.

### Legal by copying

The copy, checked as usual, mostly decides whether a nesting is legal:

```lean
inductive Wrap (α : Type) | mk : (α → False) → Wrap α
inductive C | node : Wrap C → C
-- Wrap's copy for C is Bad of §10: positivity rejects it

inductive F : Type → Type | mk : F Nat
inductive A | node : F A → A
-- A in F's index, not a parameter: no copy, positivity rejects it
```

One condition has to be checked while copying: a copy that breaks it
cannot be made at all.

```lean
inductive B | node : (n : Nat) → List (Fin n → B) → B
-- (kernel) invalid nested inductive datatype 'List', nested
-- inductive datatypes parameters cannot contain local variables.
```

`List`'s parameter mentions the field `n`, and a copy standing on its own
has no `n`.

## Where this leaves us

That is the whole kernel: three questions (infer, whnf, def eq), checked
declaration by declaration, with inductive types, their recursors,
quotients and literals. What it accepts is right, and what it rejects is
wrong.

It is also slow and large, and it never finishes some proofs: those that
compute with big numbers (§14). Every term the checker makes is a new node
at the end of the table, including every instantiated body and every step
of every whnf, and the table only grows: nothing is ever deleted. On
Lean's `Init` library that is 7.4 GB.

[changelog.md](changelog.md) takes it from here.
