# How a Lean kernel works

A proof in Lean is a term, and the proposition it proves is the term's
type. Lean's *kernel* is the small part that checks this: given a term and
a type, does the term have that type? Tactics, notation and the elaborator
only build terms; if they have bugs, the kernel still says no. What
follows builds one such kernel, cxxlean, in the order it was written: from
how to write down a variable, to a checker that gives the right answers,
though slowly and using a lot of memory. [design.md](design.md)
picks up from there: what was changed to make it fast and small, and why.

§0 names the words everything else uses, and ends with a map of the
whole kernel. Each part after it starts from the question that leads
there, shows the answer mostly in figures, on a small example worked by
hand the way the kernel works it, and ends with what is still missing.
The questions marked *You might ask* are ones that came up while cxxlean
was being written.

## 0. Terms and types

Everything the kernel looks at is a *term*: a number, a function, a
type, a proof. Every term has a *type*, which Lean shows with `#check`:

```lean
#check 2                            -- 2 : Nat
#check Nat.succ 2                   -- Nat.succ 2 : Nat
#check fun (a : Nat) => Nat.succ a  -- … : Nat → Nat
#check Nat                          -- Nat : Type
#check Nat → Nat                    -- Nat → Nat : Type
#check Type                         -- Type : Type 1
#check (1 = 1)                      -- 1 = 1 : Prop
#check (rfl : 1 = 1)                -- rfl : 1 = 1
```

`a : T` reads "a has type T". A type is a term too, so it has a type of
its own: `Nat : Type`, `Type : Type 1`. A term whose type is a *Sort*
(`Prop`, `Type`, `Type 1`, …) is called a *type*.

**Proofs are terms.** `1 = 1` is a type whose type is `Prop`: a
*proposition*. A *proof* of it is a term of that type: `rfl : 1 = 1`. So
checking a proof is checking a type: does this term have the type it
claims? That one question is the kernel's whole job.

**Three kinds of "is".** "Is" can mean three different things, so this
document writes which:

| written | read as | found by |
|---|---|---|
| `def a := 1` | a is *defined as* 1 | its declaration |
| `a : Nat` | a *has type* Nat | infer |
| `a ≡ 1` | a and 1 are *equal*, once computed | def eq |

`a` is 1 and `a` is Nat are both true, in different senses: `a ≡ 1` and
`a : Nat`.

**Two uses of ":".** The colon itself is used two ways, with the weight
on different sides:

| written | what it says | what matters |
|---|---|---|
| `2 : Nat` | a claim: the term `2` has type `Nat` | the term, `2`; infer checks the claim |
| `fun (a : Nat) => …` | a *binder*: a new variable, of type `Nat` | the type, `Nat`; `a` is only a label |

The label really is only a label: the kernel does not keep it. It stores
`fun (a : Nat) => Nat.succ a` as a Lam with `Nat` and a body that says
"the variable of this binder" by a number, not by `a` (§2). The names
in this document are there for us to read.

**The shapes of a term.** A term is built from a few kinds of node, and
the kernel has a rule for each kind:

| shape | example | what it is |
|---|---|---|
| Const | `Nat.succ`, `rfl` | a name, declared earlier in the file |
| App | `Nat.succ 2` | a function applied to an argument |
| Lam | `fun (a : Nat) => Nat.succ a` | a function |
| Pi | `(a : Nat) → Nat` | a function type: what a function takes and gives back |
| Sort | `Prop`, `Type` | a type of types |
| BVar | the `a` in that Lam's body | a variable bound by a Lam or a Pi |

Literals, `let` and projections come later.

**Shape is not type.** The shape is what a term looks like; its type is
what infer says. A function is any term whose type is a Pi, whatever its
shape:

| term | shape | type |
|---|---|---|
| `Nat.succ` | Const | `Nat → Nat` |
| `Nat.add 1` | App | `Nat → Nat` |
| `fun a => Nat.succ a` | Lam | `Nat → Nat` |
| `Nat → Nat` | Pi | `Type` |

Three functions, and one Lam among them. A Pi is a term too, with a type
of its own.

**The map.** The rest follows one question down, is this proof right,
until every part of it has an answer:

![The map: one question, split into the parts of the kernel](figures/map.svg)

## 1. Three questions

*check*

The top of the map: is this proof right? Here is a definition and a
theorem about it:

```lean
def twice (f : List Nat → List Nat) (x : List Nat) : List Nat :=
  f (f x)

theorem t : twice (List.cons 1) (twice (List.cons 2) []) = [1, 1, 2, 2] :=
  rfl
```

To accept `t`, the kernel asks three kinds of question, and everything
else in this document is one of them. Write `L` for the left side,
`twice (List.cons 1) (twice (List.cons 2) [])`.

**infer: what is the type of this term?** infer computes a type; it is
not told what to expect. To check `t`, the kernel infers the type of the
proof, then compares it with the stated type `L = [1, 1, 2, 2]` (that
comparison is def eq, below).

The proof is `rfl`, a function with two arguments that Lean fills in for
you:

```lean
rfl : {α : Type} → {a : α} → a = a
```

"Give me a type `α` and an `a : α`, and I give back a proof of `a = a`."
In full, the proof is `@rfl (List Nat) L`: a function applied to two
arguments. infer finds its type in the same steps at every function
applied to arguments, numbered in the figure:

* **1**: infer the function. Its type is a Pi (blue), one box per
  argument it takes, and one for what it returns.
* **2, 3**: infer each argument, and check that its type is what the Pi
  asks for there (≡ ✓).
* **4**: the result is what the Pi returns, with the arguments put in.

To infer an argument is to infer again, so it goes all the way down: the
lower half is infer(L).

![infer of @rfl (List Nat) L, step by step](figures/infer.svg)

It finds the type of every subterm, but computes none: infer never finds
out what `L` *is*.

**Two modes.** The checks (≡ ✓) are what make infer a checker: a term
from the file may be wrong, and a wrong argument is caught there. But
the kernel also builds terms of its own, from terms already checked: a
subterm, a body with a value put in, the result of whnf. Their arguments
are known to fit, so infer skips the checks, and with them the infer of
each argument. This is *infer_only*. In cxxlean, `check` infers a term
from the file with the checks, and `infer` infers a term already known
to be well typed, without them.

![infer_only of @rfl (List Nat) L](figures/infer-only.svg)

The lower half of the first figure is gone: infer_only never looks at
`L`.

**whnf: what is this term, at its head, once computed?** Draw a term
as its *head*, the function at the front, followed by its arguments:

![whnf of L, step by step](figures/whnf.svg)

This is *weak head normal form*: only the head is computed, as far as it
will go. Here it stops at a constructor; it would also stop at a variable
or an `axiom`, which have nothing to unfold. whnf has found out that `L`
is a `List.cons` with first element `1`, and nothing more.

**def eq: are these two terms the same, once computed?** infer found
`L = L`; the theorem says `L = [1, 1, 2, 2]`. The kernel compares the
two, pair by pair as written; where a pair differs, it computes both
heads, as whnf would, and compares again.

![def eq of L = L against L = [1, 1, 2, 2]](figures/defeq.svg)

So: **whnf computes the head of a term. def eq decides how much to
compute, goes into the arguments, and has a few rules of its own that make
two terms equal without computing. infer finds types, and calls def eq
whenever two of them must agree.** Each part below says which of the three
it is about. Mixing them up is the commonest way to get lost.

**Still missing:** how all this is written down, as data a program can walk (§2).

## 2. Writing down a term

*check › infer › terms*

§1 ran infer, whnf and def eq on `t` by hand, on terms as Lean prints
them. A program needs them written down: as data it can walk, compare
and change. Two things go wrong with the obvious way, text with names:
equal terms look different, and putting one term into another can
capture a variable. And there are millions of terms, so they must be
small.

### Names get in the way

These two functions are the same function:

```lean
fun x => x
fun y => y
```

A checker that compares terms should see them as equal, but they are
written differently. Worse, names go wrong when you substitute. `fun x =>
fun y => x` takes `x` and returns the constant function "always `x`".
Apply it to a variable that happens to be called `y` too:

![Capture: the outer y is caught by the inner binder](figures/capture.svg)

The outer `y` has been *captured* by the inner binder. To get it right,
you would have to rename the inner binder first, every time.

### Count binders instead

The fix, due to de Bruijn, is to drop names from bound variables
altogether. A variable is written as a number: how many binders you cross,
going outwards, before you reach the one that bound it.

![de Bruijn indices: a variable is a count of binders](figures/debruijn.svg)

Equal terms are now equal text, and there is nothing to capture, because
there are no names.

A number like `#1` is a *bound variable*, a `BVar` in the kernel. The
binder keeps the name only so that Lean can print the term back to you.

### What the kernel reads, and how it keeps it

Terms arrive as numbered nodes, one per line of the file that
[lean4export](https://github.com/leanprover/lean4export) writes, and the
kernel keeps them as they are. A small definition, and the lines that
make it up:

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

(A sketch: in the real lines the number is a field, names are numbered
too, and the lines in between declare `Nat` itself.) A node refers to its
children by number, a child comes before its parent, and a subterm used
twice is written once:

![The nodes of two, in a table and as a tree](figures/node-table.svg)

In cxxlean all nodes live in one array, and a term is the index of its
root node: an `Idx`, a 32-bit number. Node 37 in the file is entry 37 in
the array. A new term is a node added at the end; a node never changes
after it is made. The children are read through functions named as in
the official kernel (`src/expr.hpp`):

```cpp
// e = f a
x_.app_fn(e)          // f
x_.app_arg(e)         // a

// e = fun (x : A) => b
x_.binding_domain(e)  // A
x_.binding_body(e)    // b
```

### infer, shape by shape

infer looks at a term's shape and applies that shape's rule. In cxxlean
that is one `switch` (`src/typecheck.cpp`, simplified), and the next four
sections fill it in, case by case:

```cpp
switch (x_.kind(e)) {
  case ExprKind::Const: return infer_const(e);         // §3
  case ExprKind::Lam:   return infer_lambda(e);        // §4
  case ExprKind::FVar:  return x_.local(e).type;       // §4
  case ExprKind::BVar:  throw KernelError("loose");    // §4: never
  case ExprKind::App:   return infer_app(e);           // §5
  case ExprKind::Sort:  return sort(succ(level(e)));   // §6
  case ExprKind::Pi:    return infer_pi(e);            // §6
  // literals §14; let and projections: the same idea
}
```

Each case may call infer again on the parts, so a term is inferred from
its leaves up. Two cases need more than infer: App has to compare types
(def eq, §8), and to see a Pi it may have to compute (whnf, §7).

**Still missing:** the cases of that switch, from the leaves up: constants first (§3).

## 3. Constants

*check › infer › Const*

§2 ended with infer's switch, still empty. The first case to fill is
the leaves of a term, the constants. infer of `@rfl (List Nat) L` began
with infer of `rfl`, and `rfl` is only a name: nothing in the term says
what its type is. That was written once, in the declaration of `rfl`,
earlier in the file.

### Look it up

The kernel keeps every declaration in a table, and infer of a constant
reads the type off its row:

![infer of a constant: find its row, read its type](figures/decl-table.svg)

A theorem is recorded like a def. In cxxlean a row is a `Decl`
(`src/export.hpp`, simplified):

```cpp
struct Decl {
  DeclKind kind;                 // Def, Thm, Axiom, ...
  NameIdx name;
  std::vector<NameIdx> lparams;  // universe parameters, below
  Unchecked type;                // as read from the file
  Unchecked value;               // Def, Thm, Opaque only
  // ... more for inductive types, later
};
```

```cpp
// src/typecheck.cpp, simplified
Idx TypeChecker::infer_const(Idx e) {
  const Decl* d = find_decl(x_.const_name(e));  // its row
  if (!d) throw KernelError("unknown constant");
  return x_.instantiate_lparams(type_of(*d),    // its type
                                d->lparams, x_.const_levels(e), lv_);
}
```

`type_of` reads the type of a declaration already checked (§9).

The real function also checks that the constant is given as many universe
levels as it has parameters, and that it is declared before the
declaration being checked, so nothing can use itself or a later one.
`instantiate_lparams` is next.

### Universe parameters

Some declarations work at every rung of the ladder (§6), with one
declaration for all of them; each use says which rung. The example from
here on is Lean's own identity function, from its prelude:

```lean
#print id
-- def id.{u} : {α : Sort u} → α → α := fun {α} a => a

#check @id.{0}   -- ∀ {α : Prop}, α → α
#check @id.{1}   -- {α : Type} → α → α
```

`u` is a *universe parameter*: one `id` for every `Sort u`. A use names
the level, and infer puts it in (`instantiate_lparams`):

![infer of id.{1}: look up, then put the level in](figures/infer-const.svg)

(`Prop` is another name for `Sort 0`, and `Type` for `Sort 1`; §6.)

Why put it in? Because the type is about to be compared with others.
Leave it as declared, and the first argument already fails:

```
infer(@id.{1} Nat)
  infer(id.{1}) = {α : Sort u} → α → α     -- as declared
  argument Nat : Type, which is Sort 1
  the Pi wants Sort u
  Sort 1 ≡ Sort u?   no: u is a parameter, not 1
```

In the declaration, `u` stands for any level. In this use it is 1, and
the type has to say so: `{α : Sort 1} → α → α`, and then `Nat` fits.
The same holds for a level computed from parameters. `Prod.{u, v}` makes
a type in `Type (max u v)`; used as `Prod.{0, 1}`, that is `Type (max 0
1)`, and to compare it with anything the kernel must work out that
`max 0 1` equals `1`.

*You might ask: `List.{u}` and `Prod.{u, v}` both have a `u`; the same
one?* No: a parameter belongs to its declaration, like a function's
argument name.

### instantiate_lparams, by hand

We want the type with the level put in wherever it occurs, without
copying the parts that hold no level. A level can sit in two kinds of
node: a `Sort`, and a constant used at some level, like `List.{u}`.
`instantiate_lparams` walks the term and
changes those two; every other node is rebuilt only if one of its
children changed. Take `List.length` (Lean names its parameter `u_1`):

```lean
#check @List.length.{u}   -- {α : Type u} → List.{u} α → Nat
#check @List.length.{0}   -- {α : Type} → List.{0} α → Nat
```

![instantiate_lparams on List.length's type: new nodes and shared ones](figures/lparams.svg)

`#0` and `Nat` hold no level, so they come back as the same index, and
the new tree shares them with the old one. A node changes when something
under it does: `List.{u}` changed, so the App above it, and the Pis above
that, are new nodes.

```cpp
// src/expr.cpp, simplified
Idx Exprs::instantiate_lparams_go(Idx e) {
  if (const Idx* r = lp_done_.find(e)) return *r;  // memoized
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

Inside a level the walk is the same (`Levels::instantiate`): a parameter
becomes its level, and a `succ`, `max` or `imax` with a changed part is
rebuilt, simplified on the way:

```lean
#check @Prod.{u, v}   -- Type u → Type v → Type (max u v)
#check @Prod.{0, 1}   -- Type → Type 1 → Type 1
```

`max u v` at u = 0, v = 1 is rebuilt as `1`, not as `max 0 1`.

**Still missing:** the cases with a binder, where a variable's type lies outside the term being looked at (§4).

## 4. Going under a binder

*check › infer › Lam*

A constant's type is looked up. The next case, a `fun`, is harder: its
type depends on the type of its body, and the body uses a variable whose
type is written outside it, on the binder. To work on the body, the
kernel has to go under the binder.

### Lam and Pi: a function, and the type of a function

Of the shapes in §0, this section is about two, up close. (A function
need not be a Lam, §0; eta, §8, is the rule that bridges the two:
`Nat.succ ≡ fun x => Nat.succ x`.)

```lean
fun (a : Nat) => Nat.succ a      -- a Lam
(a : Nat) → Nat                  -- a Pi
#check fun (a : Nat) => Nat.succ a   -- Nat → Nat
```

A *Lam* is a function: a term you can apply to an argument, and it
computes, `(fun a => Nat.succ a) 2 ≡ Nat.succ 2`. A *Pi* is a type: the
type of such functions, saying what they take and what they give back.
The Lam has the Pi as its type:

```
fun (a : Nat) => Nat.succ a  :  (a : Nat) → Nat
```

A Pi's result type may use the argument, as in `(n : Nat) → Vec Nat n`.
When it does not, Lean writes the Pi as an arrow: `Nat → Nat`.

In the kernel both are one kind of node, with two parts: the argument's
type, and a body. In a Lam the body is the value the function gives
back; in a Pi it is the type of that value. id's value and its type:

![id's value and type, with each binder's scope as a box](figures/lam-pi.svg)

Each binder's scope is a box, and a bvar counts the boxes around it from
the inside out. The type of `a` is inside α's box but not inside a's own,
so its `#0` is α. The body is inside both: in the value it is `a`, the
nearest, `#0`; in the type the result is `α`, one box further out, `#1`.

*You might ask: so id's type is `Pi (Sort u) (Pi α α)`?* Yes:
`Pi (Sort u) (Pi #0 #1)`.

### A loose bvar has no type

**infer** works one subterm at a time: the type of `f a` comes from
infer(f) and infer(a), each worked out on its own (§5). For
`fun (a : Nat) => Nat.succ a`, whose type should be `(a : Nat) → Nat`,
it needs the type of the body, `Nat.succ #0`, on its own. And there it
gets stuck:

![A loose bvar: the body on its own](figures/loose.svg)

That is the conflict. infer wants to look at a subterm by itself, but a
bvar means something only together with the binders around it: `#0` is
"the variable of the first binder out", and its type was written on that
binder. Cut off from its binder, `#0` is *loose*. There are two ways out:
carry the binders along on the way down (Way 1), or give the variable a
meaning of its own before going in (Way 2).

### Way 1: keep the numbers

Keep a stack of the binder types, and read `#n` as "the entry n from the
top". By hand, on id's value:

![Way 1: a stack of binder types, and the shift](figures/way1.svg)

The same shift is owed by every type carried from one depth to another,
to be compared or put in a result.

### Way 1, fixed

Way 1 can be made to work: each time the walk goes under a binder, raise
every bvar in the stack by 1, and lower them by 1 when it comes back out.
Then every entry is always written as seen from where the walk stands,
and `#n` is entry n as it is:

![Way 1, fixed: shift the whole stack at every binder](figures/way1-fixed.svg)

The counting has not gone away, only moved: every binder, in and out,
rewrites the whole stack, and a type taken out of it still has to be
shifted wherever it is carried. Way 2 drops the counting instead.

### Way 2: give the variable a name

Replace `#0` once, on the way in, by a *free variable* (`FVar`): a name,
whose type goes in a table, the *local context*.

![Way 2: free variables and a local context](figures/way2.svg)

The price is one walk over the body per binder, to put the FVar in
(`instantiate`, `src/expr.cpp`), and one more at the end to take it out
again (`abstract`), when a binder goes back around the result:

![Going under a binder: instantiate, then abstract](figures/open-close.svg)

`push_local` makes the FVar and its entry in the context. This is the
*locally nameless* way: bound variables are numbers, free ones are names.
The official kernel works this way, and so does `intro a` in a tactic
proof: the goal loses its `∀ a : Nat`, and `a : Nat` is listed above it.

### By hand: infer of id's value

`infer_lambda` opens every binder of a run of funs, one pass of its loop
each, then infers the body on its own, and wraps the answer back in Pis.
The code, numbered, and the loop run on id's value:

![infer_lambda on id's value, with its code](figures/infer-lambda.svg)

<details><summary>The code, as text</summary>

```cpp
// src/typecheck.cpp, simplified
Idx TypeChecker::infer_lambda(Idx e) {
  std::vector<Idx> xs;  // FVars, outermost first
  while (x_.kind(e) == ExprKind::Lam) {                // 1
    Idx d = instantiate(x_.binding_domain(e), xs);     // 2
    xs.push_back(x_.push_local(d));                    // 3
    e = x_.binding_body(e);                            // 4
  }
  Idx b = instantiate(e, xs);                          // 5
  return x_.mk_pi(xs, infer(b));                       // 6
}
```

</details>

`binding_domain` takes a binder's type and `binding_body` the rest. The
type is instantiated with the FVars made so far, as it may use them: in
pass 2, a's type `#0` becomes α. The answer is id's declared type, so
id checks.

**Still missing:** application, which joins the pieces (§5).

## 5. Applying a function

*check › infer › App*

With constants and funs, infer reaches every leaf of a term; what joins
them is application, `f a`. §1 drew how infer handles it; here is the
rule behind the drawing, and the code.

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
@id.{1}         : {α : Type} → α → α
@id.{1} Nat     : (α → α) with Nat for α  =  Nat → Nat
```

### By hand: id applied

`@id.{1} Nat Nat.zero` is id applied to two arguments. infer does what
§1 drew, and the numbers in the figure are the comments in the code:

![infer_app of @id.{1} Nat Nat.zero, with the code's names](figures/infer-app.svg)

```cpp
// src/typecheck.cpp, simplified
Idx TypeChecker::infer_app(Idx e, bool infer_only) {
  const AppArgs args = x_.get_app_args(e);
  Idx t = infer(x_.get_app_fn(e));      // 1: f's type
  for (const Idx a : args) {
    t = ensure_pi(t);                   // (x : A) → B
    if (!infer_only &&                  // 2, 3: a : A?
        !is_def_eq(infer(a), x_.binding_domain(t)))
      throw KernelError("application type mismatch");
    t = x_.instantiate(x_.binding_body(t), a);  // 4: B, a for x
  }
  return t;
}
```

The ✓s are the `is_def_eq` calls. Here instantiate puts in the argument
itself, `Nat`, not an FVar. (The real code puts the arguments in only
when it must, not one at a time, which saves remaking the rest of the
type for every argument: design.md §17.)

*You might ask: does infer always look at the argument?* When checking,
yes. When the kernel only needs the type of a term it has already
checked, it skips `a_type` and the comparison (`infer_only`, §1).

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

**Still missing:** the types of types, for Sort and Pi (§6); then the two helpers App leans on, whnf (§7) and def eq (§8).

## 6. What type is a type?

*check › infer › Sort, Pi*

Every case so far returned a type, and App checks one: the type of `a`
against what `f` asks for. But a type is a term too. What is the type of
`Nat`, of `Nat → Nat`, of `Type`? That is the last part of infer's
switch: Sort and Pi.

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
level* u: `Prop` is another name for `Sort 0`, `Type` for `Sort 1`, and
`Type 1` for `Sort 2`.

![The universe ladder](figures/ladder.svg)

**infer** of a Sort is one line:

```
Sort u  :  Sort (u+1)
```

### Where a Pi lives

**infer** of a Pi: which rung is `α → α` on? Lean's answers, with every
rung written as a Sort (`Prop` stands for `Sort 0`, `Type` for `Sort 1`):

| the Pi `(x : A) → B` | A lives in | B lives in | the Pi lives in |
|---|---|---|---|
| `Nat → Nat` | `Sort 1` | `Sort 1` | `Sort 1` |
| `Nat → Type` | `Sort 1` | `Sort 2` | `Sort 2` |
| `{α : Type} → α → α` | `Sort 2` | `Sort 1` | `Sort 2` |
| `∀ {α : Prop}, α → α` | `Sort 1` | **`Sort 0`** | **`Sort 0`** |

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

### By hand: the type of id's type

**infer** of id's type, `{α : Sort u} → (a : α) → α`. Two binders, so two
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
the kernel brings both sides to a normal form, and compares those
(`normalize`, `src/level.cpp`):

![Normalizing max (max u v) (max (u+1) (v+1))](figures/normalize.svg)

Two levels are equal when their normal forms are the same tree
(`is_equivalent`).

This is not complete: `max (imax u v) v` and `imax u v` are equal for every
u and v (try v = 0, then v ≠ 0), but their normal forms differ. That errs
on the safe side. A checker that misses an equality rejects a good proof;
it never accepts a bad one.

**Still missing:** whnf, which §5 used to find a Pi (§7).

## 7. whnf

*check › whnf*

infer is complete, except where §5 leaned on two helpers: `ensure_pi`
had to compute `Endo` to see a Pi, and the check of an argument compares
two types. Both need a term computed, but only as far as its head. That
is whnf.

### By hand

**whnf** of `@id _ twice (List.cons 1) []`: id applied to `twice`,
and the result applied to two more arguments.

![whnf of @id _ twice (List.cons 1) [], step by step](figures/whnf-id.svg)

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

![The whnf loop](figures/whnf-loop.svg)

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

Only a constant at the head, and only a `def` or a `theorem`: they have a
value. What does not unfold, and so stops whnf:

```
axiom k           no value
opaque o          a value, promised never to be unfolded
Nat, List.cons    inductive types and constructors: no value
x                 a variable
Sort, Pi, fun     already as computed as they get
```

`instantiate_lparams` again (§3): `id.{1}` unfolds to id's value with
u := 1.

```cpp
// src/whnf.cpp, simplified
Idx TypeChecker::unfold_definition(Idx e) {
  if (x_.kind(e) == ExprKind::App) {    // f a: unfold f, keep a
    Idx f = unfold_definition(x_.app_fn(e));
    return f == kNone ? kNone : x_.app(f, x_.app_arg(e));
  }
  const Decl* d = is_delta(e);          // a def or theorem constant
  if (!d) return kNone;
  return x_.instantiate_lparams(value_of(*d), d->lparams,
                                x_.const_levels(e), lv_);
}
```

*You might ask: what is `MData` in the code?* Metadata the elaborator
puts around a term, for its own use. The kernel ignores it: whnf, infer
and def eq all look straight through it.

*You might ask: infer and whnf both walk a term and return a term; what
keeps them apart?* What they return. infer returns the type of the
term, and never unfolds anything, except to find a Pi (§5). whnf returns
the same term, computed at the head, and never asks for a type.

**Still missing:** comparing two terms (§8).

## 8. def eq

*check › def eq*

whnf computes one term. Now compare two: §5's argument check, `a`'s type
against `A`, and §1's `L = L ≡ L = [1, 1, 2, 2]`. def eq decides whether
two terms are the same once computed, using whnf, and computing as
little as it can.

### Four steps, every time

**def eq** does not know in advance where the work is. Every comparison,
of whole terms or of two arguments deep inside, runs the same four steps
(`is_def_eq_core`, `src/defeq.cpp`):

![def eq: four steps](figures/defeq-steps.svg)

In step 1, two Sorts compare their levels (§6), and two funs or two Pis
compare their parts (below).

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

![Which side to unfold: the higher one](figures/height.svg)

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
  (two more, structure eta and unit-like
   types, come with structures, §12)

comparing
  congruence  f a ≡ g b, if f ≡ g and a ≡ b (step 4)
  binders     fun (x : A) => b ≡ fun (x : A') => b',
              if A ≡ A' and b ≡ b' (step 1)
```

The second group is what def eq has on top of whnf: computed to the end,
the two sides still differ, and a rule says they are equal anyway.

### By hand: eta

`fun x => Nat.succ x ≡ Nat.succ`:

![eta: fun x => Nat.succ x against Nat.succ](figures/eta.svg)

The binder rule is §4 again: to compare two bodies, put the same FVar in
both, then compare what comes out.

*You might ask: the new body still has `Nat.succ` in it; why is it not
wrapped again, and again?* Eta starts only when one side is a Lam and
the other is not. After one wrap both sides are Lams, and the binder rule
peels them together; the bodies, `Nat.succ x` on both sides, are not Lams,
so eta does not start. (`Nat.succ x : Nat` is not even a function.) Each
wrap is used up against one Lam of the other side, and there are only so
many:

```
fun x y => f x y  ≡  f
  eta:     f  ⇒  fun x => f x
  binders: fun y => f x y  ≡  f x
  eta:     f x  ⇒  fun y => f x y
  binders: f x y  ≡  f x y      equal
```

### By hand: proof irrelevance

```lean
theorem a : 1 = 1 := rfl
theorem b : 1 = 1 := Eq.refl 1
```

![proof irrelevance: a against b](figures/proof-irrel.svg)

This rule needs types, so here def eq calls infer. It is also why a
theorem is unfolded last: its proof hardly ever matters.

*You might ask: does def eq remember what it found?* Yes. A pair found
equal is not compared again (`eqv_success_`), and neither is a pair of
arguments that failed in step 3 (`eqv_failure_`).

**Still missing:** the whole of it, on a declaration and on a file (§9).

## 9. Checking a declaration

*check*

infer, whnf and def eq are all there. Back to the top of the map: one
declaration, then a whole file.

### By hand: t

Back to §1. Accepting `t` takes four checks, each one of the three
questions:

![Checking theorem t: four steps](figures/check-decl.svg)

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
rejected, "unknown constant loop (declared later)".

![File order: each declaration sees only the ones before it](figures/file-order.svg)

Without this, `def bad : False := bad` would prove `False`. So there is no recursion in the
kernel's terms at all: Lean turns every recursive definition into one
that uses a recursor (later).

Universe levels are checked the same way: a declaration may only use its
own parameters. `id.{u}` with a `Sort v` somewhere inside is rejected.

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

**Still missing:** data: every `Nat` so far was assumed (§10).

## 10. Inductive types

*data › declare*

The kernel so far checks a language of functions and axioms: every
`Nat` and `List` above was assumed. Data has to come from somewhere. A
file adds a new type with an `inductive` declaration, and the kernel
must check that it is safe: that no use of it can prove `False`.

The checks are rules. Each one below comes as what it says, examples
accepted and rejected, and how the kernel checks it. Why a rule is
needed, what proof of `False` it stops, is folded away under *Why?*: the
rest reads without it.

### Where a new type lives

```lean
inductive Nat : Type
  | zero : Nat
  | succ : Nat → Nat
```

`: Type` puts `Nat` into the band of `Type`, on the ladder of §6. Read a
band as a *list* of its members: `A : Sort k` says that `A` is on the list
of `Sort k`. A declaration adds one name to one list:

![inductive Nat adds Nat to the band of Type](figures/inductive-adds.svg)

The values of `Nat` are what its *constructors* build, and what a
constructor takes, its values hold: its *fields*. The export gives the
type, its constructors and its recursor (§11) as one *block*, checked
together (`src/inductive.cpp`).

### What a field may hold

For `inductive I : Type`, the type of each field must be on `Type`'s list
or a lower one. **infer** finds the list: it is the type of the field's
type. Five declarations with one field each; above each, that infer, and
Lean's verdict:

```lean
-- Nat : Type                    ✓
inductive I1 : Type | mk (n : Nat) : I1
-- Nat → Nat : Type              ✓
inductive I2 : Type | mk (f : Nat → Nat) : I2
-- List Bool : Type              ✓
inductive I3 : Type | mk (xs : List Bool) : I3
-- Bool → Type : Type 1          ✗ too high
inductive I4 : Type | mk (g : Bool → Type) : I4
-- Type : Type 1                 ✗ too high
inductive I5 : Type | mk (t : Type) : I5
```

Lean's message for `I5`, and the same field one rung up:

```lean
-- error: Invalid universe level in constructor `I5.mk`: Parameter `t`
-- has type Type at universe level 2, which is not less than or equal
-- to the inductive type's resulting universe level 1

-- Type : Type 1, and I6 is on Type 1's list    ✓
inductive I6 : Type 1 | mk (t : Type) : I6
```

<details><summary>Why?</summary>

A value of `I5` would hold any member of `Type`'s list, `I5` itself
among them: `I5.mk I5 : I5`. A type whose values can hold that very type
is what Russell's paradox needs, the set of all sets that are not
members of themselves, and with it comes a proof of `False`. `I6` cannot
hold itself: `I6.mk I6` is rejected, as `I6` is on the list of `Type 1`.

</details>

*You might ask: where is the "+1" in this rule?* In `Sort k : Sort (k+1)`.
`β : Type` is fine for `β`; the question is where the field's type lives,
and `Type` lives one up, in `Type 1`.

A proposition (`I : Prop`) may have fields of any type: Prop is
impredicative, as with `imax` in §6.

### Parameters and indices

Some types take arguments. Which of them are fixed for the whole type,
and which change from value to value?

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

**What they mean.** With `α := Bool`, or `Nat` and `a := 2` for `Eq`:

![List, Vec and Eq as families of types](figures/families.svg)

`List Bool` is one type; `Vec Bool` a family, one type per length; `Eq 2`
a family, one type `2 = b` per `b`, of which `refl` builds only `2 = 2`.

**Where it shows.** In what each constructor returns:

![Parameters, fields and indices in three constructors](figures/params-fields.svg)

What every constructor returns as it is, is a *parameter* (blue): fixed
for the whole family, and not held by any value, like a C++ template
parameter. What a constructor fills in is an *index* (orange): it picks
the member of the family.

**How the kernel checks it.** The parameters are a number, `numParams`,
that the export gives with each type: the first `numParams` binders. The
kernel does not work it out; it checks it (`check_inductive_types`,
`check_constructors`, `check_uniform_ind_occs`):

![Checking numParams on Vec, and two declarations that fail](figures/params-check.svg)

**How Lean finds the number.** Every binder before the colon is a
parameter, or an error if it is not used as one. Then binders after the
colon are promoted, from the left, while each passes the same checks; it
stops at the first that fails (`fixedIndicesToParams` in Lean's
source). `#print` shows the count:

![Four declarations: which places can be parameters](figures/params-examples.svg)

<details><summary>Harder cases</summary>

The middle counts too, and a place that cannot be a parameter makes its
variable a field, which holds a type, so the type must go up to `Type 1`:

![Harder cases: G, H, H2, K and W](figures/params-harder.svg)

</details>

So the count depends on the constructors' types, however they are
written, and on which side of the colon each binder is:

![HEq: the count depends on refl's type, and on the side of the colon](figures/params-heq.svg)

### By hand: checking Vec.cons

```
@Vec.cons : {α : Type} → {n : Nat} → α → Vec α n → Vec α (n + 1)
```

`check_constructors` walks down its Pis, one binder at a time:

| binder | what | check |
|---|---|---|
| `{α : Type}` | parameter | the type's own α? ✓ (the same FVar) |
| `{n : Nat}` | field | `Nat` in Type's list? ✓ |
| `(a : α)` | field | `α : Type` ✓ |
| `(v : Vec α n)` | field | in Type's list ✓; positive (below) ✓ |
| `Vec α (n + 1)` | the result | a type of the block, `α` as it is ✓ |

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

![Ev and Od refer to each other](figures/mutual.svg)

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

In the type of each field, the type being declared may appear only at
the far right:

![Positivity: look inside each field's type](figures/positivity.svg)

The easy one to miss is the third: the arrow that counts is the field's
own, inside its type. Lean, on the second:

```lean
inductive Bad : Type
  | mk : (Bad → False) → Bad
-- (kernel) arg #1 of 'Bad.mk' has a non positive occurrence
-- of the datatypes being declared
```

<details><summary>Why?</summary>

If the kernel let `Bad` through:

```lean
def f : Bad → False := fun b => match b with | .mk g => g b
#check f (.mk f)   -- False
```

`f` takes a `Bad` apart and applies what it finds to the same `Bad`:

![Without positivity, Bad proves False](figures/bad.svg)

</details>

**Still missing:** a way to use a value of the new type (§11).

## 11. Recursors

*data › use*

§10 checked that `Nat` and its constructors are safe to add.
Constructors build values; nothing yet takes one apart. That is the
recursor: the one way to use a value, to compute with it or prove
something about it, by cases on how it was built.

### The one way to use a value

To use a value `n : Nat` is to build something from it: a number, as
`double n`, or a proof, as of `0 + n = n`. The recursor `Nat.rec` does
both. Start from induction, as it is written in words:

```
To prove P n for every n:
  ① P 0
  ② for every n: if P n, then P (n + 1)
Then P t, for every t.
```

Line by line, in Lean, that is the type of `Nat.rec`:

| induction | `Nat.rec`'s type |
|---|---|
| the property `P` | `motive : Nat → Sort u` |
| ① `P 0` | `motive Nat.zero` |
| ② for every `n`, `P n` gives `P (n + 1)` | `(n : Nat) → motive n → motive (n + 1)` |
| then `P t`, for every `t` | `(t : Nat) → motive t` |

One thing is wider than induction: the motive may go into any `Sort`,
not only `Prop`, so the same recursor builds data too, as `double` does
below. And `Nat.rec` also computes. Read it as if it were this
definition:

```lean
def Nat.rec {motive : Nat → Sort u}          -- what to build
    (z : motive Nat.zero)                     -- how: the zero case
    (s : (n : Nat) → motive n → motive (n + 1))  -- how: the succ case
    (t : Nat) : motive t :=                   -- for which t
  match t with
  | zero   => z
  | succ n => s n (Nat.rec z s n)
```

The header is `Nat.rec`'s type: what it takes and gives back. The two
lines of the `match` are what it does, one per constructor: on `zero`,
the zero case; on `succ n`, the succ case, given `n` and the result for
`n`, which is `Nat.rec` again, one step down. (Under another name, Lean
accepts this definition, and it computes the same as `Nat.rec`.)

*You might ask: then why is `Nat.rec` not simply this definition?*
Because Lean turns `match` and recursion into `Nat.rec` (§12): defined
this way, it would be defined by itself. In the kernel `Nat.rec` is a
constant with a type and no value, and the two lines are built-in rules,
iota (§12).

**`double`** fills the four slots:

```lean
def double (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat)   -- for every n, a Nat
    0                                -- the result for zero
    (fun _ ih => Nat.succ (Nat.succ ih))
                                     -- from ih, the result for n,
                                     -- the result for n + 1
    n

example : double 2 = 4 := rfl
```

The *motive* says what to build for each `n`; here a `Nat`, whatever `n`
is. The two cases are the *minor premises*; `ih`, the result for `n`
handed to the succ case, is the *induction hypothesis*; and `n`, the
value taken apart, is the *major premise*.

To compute `double 2`, name the pieces. Write `s` for `double`'s succ
case, and `…` for the arguments before the major premise:

```
s    :=  fun _ ih => Nat.succ (Nat.succ ih)
…    :=  (motive := fun _ => Nat) 0 s
```

Then follow the `match` of `Nat.rec`:

```
Nat.rec … 2  ⇒  s 1 (Nat.rec … 1)     2 is succ 1: the succ line
Nat.rec … 1  ⇒  s 0 (Nat.rec … 0)     1 is succ 0: the succ line
Nat.rec … 0  ⇒  0                     the zero line
so  Nat.rec … 1  ⇒  s 0 0  ⇒  Nat.succ (Nat.succ 0)  =  2
    Nat.rec … 2  ⇒  s 1 2  ⇒  Nat.succ (Nat.succ 2)  =  4
```

**A proof by induction is the same recursor.** To prove `0 + n = n`
for every `n` is to build, for each `n`, a proof of `0 + n = n`: a
different proposition for each `n`. That is why the motive is a
function, and not one type:

```
motive          :=  fun n => 0 + n = n
motive 0        ≡   0 + 0 = 0                the zero case builds this
motive (n + 1)  ≡   0 + (n + 1) = n + 1      the succ case builds this
```

*The zero case*, a proof of `0 + 0 = 0`: `0 + 0` computes to `0`, so the
goal is `0 = 0`, and `rfl` proves it.

*The succ case*, given `n` and `ih : 0 + n = n`, a proof of
`0 + (n + 1) = n + 1`. Addition recurses on its right side, so one step
of computing turns the goal into a statement about `0 + n`:

```
goal   0 + (n + 1)       =  n + 1
  ≡    Nat.succ (0 + n)  =  Nat.succ n        (one step of +)
ih     0 + n             =  n
congrArg Nat.succ ih  :  Nat.succ (0 + n) = Nat.succ n     ✓
```

`congrArg f : a = b → f a = f b` applies one function to both sides of
an equation. Together:

```lean
theorem zero_add' (n : Nat) : 0 + n = n :=
  Nat.rec (motive := fun n => 0 + n = n)
    rfl                                -- the zero case
    (fun _ ih => congrArg Nat.succ ih) -- the succ case
    n
```

**The same proof with tactics.** `induction` builds this term for you,
and each branch's goal is the motive at that constructor:

```lean
theorem zero_add'' (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl                              -- goal: 0 + 0 = 0
  | succ n ih => exact congrArg Nat.succ ih  -- goal: 0 + (n + 1) = n + 1
```

`#print zero_add''` shows the term it built:

```
fun n => Nat.recAux (Eq.refl (0 + 0)) (fun n ih => congrArg Nat.succ ih) n
```

`Nat.recAux` is `Nat.rec` written with `0` and `n + 1`, so it is the
term above:

| tactics | term |
|---|---|
| `induction n` | `Nat.rec (motive := fun n => 0 + n = n) … n` |
| `\| zero => rfl` | the zero case, `rfl` |
| `\| succ n ih => …` | the succ case, `fun n ih => …` |
| a branch's goal | the motive at that constructor |

The zero case is the base case of an induction, and the succ case its
step, with `ih` as its hypothesis.

### The recipe

Lean's exporter hands the kernel each recursor, but the kernel builds its
own and compares (below). Every recursor follows one recipe, in six
parts. Vec.rec has all six:

![The six parts of Vec.rec](figures/recipe.svg)

The motive takes the indices and a value of the type, and gives a Sort;
there is one minor premise per constructor; the result is the motive at
the indices and the major premise. On Nat and List, with fewer parts:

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
```

A minor premise is made from its constructor, binder by binder:

![The cons case of Vec.rec, made from Vec.cons](figures/minor.svg)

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

The two types of §10, which say that `n` is even and that `n` is odd:

```lean
mutual
inductive Ev : Nat → Prop      -- Ev n: n is even
  | zero : Ev 0
  | succ : Od n → Ev (n + 1)   -- n odd, so n + 1 even
inductive Od : Nat → Prop      -- Od n: n is odd
  | succ : Ev n → Od (n + 1)   -- n even, so n + 1 odd
end
```

Induction over them proves two properties at once, as it is written in
words:

```
To prove P n for every even n, and Q n for every odd n:
  ① P 0
  ② if n is odd and Q n, then P (n + 1)
  ③ if n is even and P n, then Q (n + 1)
Then P n for every even n, and Q n for every odd n.
```

`P` and `Q` must be proved together: ② needs `Q`, and ③ needs `P`.
Line by line, in Lean:

| induction | Lean |
|---|---|
| `P`, `Q` | `motive_1 : (n : Nat) → Ev n → Prop`, `motive_2 : (n : Nat) → Od n → Prop` |
| ① | `motive_1 0 Ev.zero` |
| ② | `(h : Od n) → motive_2 n h → motive_1 (n + 1) (Ev.succ h)` |
| ③ | `(h : Ev n) → motive_1 n h → motive_2 (n + 1) (Od.succ h)` |
| then `P` for the even | `(t : Ev n) → motive_1 n t`: this is `Ev.rec` |
| and `Q` for the odd | `(t : Od n) → motive_2 n t`: this is `Od.rec` |

"`n` is odd" becomes a proof, `h : Od n`, and the motives take it too,
so that a property may also say something about the proof; for `P` alone,
`motive_1 := fun n _ => P n`. So `Ev.rec` and `Od.rec` are the two halves
of one principle: the same motives and cases, and a different last line.
Read as definitions, they call each other:

```lean
def Ev.rec m₁ m₂ z s₁ s₂ (t : Ev n) : m₁ n t :=
  match t with
  | .zero   => z
  | .succ h => s₁ h (Od.rec m₁ m₂ z s₁ s₂ h)   -- h : Od n
def Od.rec m₁ m₂ z s₁ s₂ (t : Od n) : m₂ n t :=
  match t with
  | .succ h => s₂ h (Ev.rec m₁ m₂ z s₁ s₂ h)   -- h : Ev n
```

**For any mutual block.** Say it has types `I₁ … I_k`. Induction over it
proves one property per type, with one case per constructor of every
type; in each case, a field whose type is one of the block's types gives
a hypothesis, the property of *that field's* type. In Lean, every
recursor of the block, `I₁.rec … I_k.rec`, takes:

1. the block's parameters, once;
2. one motive per type: `motive_j` takes `I_j`'s indices, then a value of
   `I_j`;
3. one minor premise per constructor of *every* type, in the block's
   order: the constructor's fields; then an IH for each field of a block
   type `I_l`, with `motive_l` (under the field's arrows, if it is a
   function, §11 below); then `motive_j` at the constructor's result,
   `I_j` being the constructor's own type;
4. to 6. its own type's indices, a major premise of its own type, and its
   own motive at them.

So the recursors of a block differ only in 4 to 6. Take a block of
three types, `A` and `B` with an index, `C` without, and a function
field in `C`:

```lean
mutual
inductive A (α : Type) : Nat → Type
  | a0 : A α 0
  | a1 : α → B α n → A α (n + 1)
inductive B (α : Type) : Nat → Type
  | b : A α n → C α → B α n
inductive C (α : Type) : Type
  | c : (Nat → C α) → C α
  | leaf : C α
end
```

Drawn, with one colour per type:

![How a mutual block's recursors are built, one colour per type](figures/mutual-rec.svg)

And `A.rec` as Lean 4.35 gives it:

```
@A.rec : {α : Type}                                   -- 1.
  → {motive_1 : (n : Nat) → A α n → Sort u}           -- 2.
  → {motive_2 : (n : Nat) → B α n → Sort u}
  → {motive_3 : C α → Sort u}
  → motive_1 0 A.a0                                   -- 3. a0
  → ({n : Nat} → (x : α) → (y : B α n)                --    a1: y is a B,
       → motive_2 n y                                 --    so motive_2
       → motive_1 (n + 1) (A.a1 x y))
  → ({n : Nat} → (x : A α n) → (y : C α)              --    b
       → motive_1 n x → motive_3 y
       → motive_2 n (B.b x y))
  → ((f : Nat → C α) → ((i : Nat) → motive_3 (f i))   --    c
       → motive_3 (C.c f))
  → motive_3 C.leaf                                   --    leaf
  → {n : Nat} → (t : A α n) → motive_1 n t            -- 4. to 6.
```

`B.rec` ends in `{n : Nat} → (t : B α n) → motive_2 n t`, and `C.rec` in
`(t : C α) → motive_3 t`; everything before is the same.

### A field that is a function

A recursive field can be a function, giving a value of the type for
every argument. Its IH is a function too:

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

`Nat.rec`'s motive goes to any `Sort u`. Not every recursor's does. Two
propositions from Lean's library, "a and b" and "a or b":

```lean
inductive And (a b : Prop) : Prop      -- a ∧ b
  | intro (left : a) (right : b)       -- a proof of each
inductive Or (a b : Prop) : Prop       -- a ∨ b
  | inl (h : a)                        -- a proof of a,
  | inr (h : b)                        --   or one of b
```

(`And` is in fact a `structure` with fields `left` and `right`, which
comes to the same.) Their recursors:

```
@And.rec : {motive : a ∧ b → Sort u} → ...    -- into any Sort
@Or.rec  : {motive : a ∨ b → Prop}   → ...    -- into Prop only
```

`And` has one constructor, whose fields are proofs; `Or` has two. The
rule: a proposition's recursor builds into any Sort only if

```
it is not in a mutual block,
it has at most one constructor, and
each field is a proof, or appears in the constructor's result

any Sort:   And, True, False, Eq, Iff
Prop only:  Or, Exists (its witness is data), Ev, Od
```

<details><summary>Why?</summary>

Suppose `Or.rec` could build a `Bool`:

```lean
def which (t : a ∨ a) : Bool :=
  Or.rec (fun _ => true) (fun _ => false) t
```

![If Or.rec could build a Bool, true ≡ false](figures/large-elim.svg)

A proof must not tell how it was made: which constructor, or what data.
A field that appears in the constructor's result tells nothing new: the
type already says it.

</details>

The recursor then has one more universe parameter, `u`, than the type.

### Compare, do not trust

The export carries every recursor. One wrong rule, or one `Sort u` too
many in a type, and anything can be proved; so the kernel builds its own
from the recipe (`mk_rec_infos`, `declare_recursors`) and compares, node
by node up to binder names (`is_equal`, `src/inductive.cpp`).

**Still missing:** recursors that compute (§12).

## 12. iota: recursors compute

*data › compute*

Recursors are declared and checked. Now they have to compute, or
`double 2 = 4 := rfl` fails: that is one more rule for whnf.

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

<details><summary>You might ask: who turns a definition by pattern matching into
<code>Nat.rec</code>?</summary>

Lean's elaborator, before the kernel sees anything: an export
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

</details>

### The rules, as the kernel keeps them

§11 read `Nat.rec` as a definition by `match`: its two lines are the
rules, and Lean prints them with the recursor:

```lean
#print Nat.rec
-- Nat.rec zero succ Nat.zero ==> zero
-- Nat.rec zero succ n.succ   ==> succ n (Nat.rec zero succ n)
```

The kernel makes each rule from the same recipe as the recursor's type
(§11): a constructor's case gets its fields and, for each IH, the
recursor called on that field. It keeps a rule as a `fun` over the
parameters, motives and cases, then the constructor's fields, ready for
iota to apply:

```
fun motive z s n => s n (Nat.rec motive z s n)
```

### By hand: how the kernel runs it

§11 computed `double 2` to the end, as the `match` says. The kernel gets
there differently: **whnf** applies one rule, as a stored `fun`, and
stops as soon as the head is a constructor. Delta and beta give
`Nat.rec M 0 s 2`, and then:

![iota on Nat.rec M 0 s 2](figures/iota.svg)

The inner `Nat.rec M 0 s 1` is left as it is. def eq, comparing with `4`,
which is `succ (succ 2)`, finds equal heads and goes into the arguments:
`Nat.rec M 0 s 1 ≡ 2` goes the same way, down to `Nat.rec M 0 s 0`, where
the zero rule gives `0`.

*You might ask: is iota working out the motive?* No. The motive is an
argument, given like the others; infer already checked it. iota computes
a value: which case to take, and what to hand it.

### In the code

`inductive_reduce_rec` (`src/whnf.cpp`) does what the figure did:

1. split the arguments as its first row shows: parameters, motives,
   minors, indices, the major premise, and any extra arguments after it;
2. put the major premise in whnf (a structure is taken apart by eta
   instead, below);
3. if it is a constructor, apply that constructor's rule to the
   parameters, motives and minors, then to the constructor's fields, then
   to the extra arguments. The indices are dropped: the constructor fixes
   them. whnf_core does the betas.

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

| the major premise | | iota |
|---|---|---|
| `Nat.rec M z s (succ k)` | a constructor | takes its rule |
| `Nat.rec M z s (pred 3)` | computes to one | whnf gives `succ 1`, then the rule |
| `Nat.rec M z s n` | a variable | stuck |

Stuck is right for `n`: it may be zero or a successor. Two rules can still
turn a major premise into a constructor without computing it:

**K.** For `Eq`, a proof `h : 1 = 1` can only be `Eq.refl 1`, so iota
may use that in place of `h`, a variable:

```lean
example (h : 1 = 1) : @Eq.rec Nat 1 (fun _ _ => Nat) 5 1 h = 5 := rfl
```

Iota may do this for a *K target*: a proposition alone in its block, with
one constructor that has no fields, like `Eq` and `True`. With no fields,
the constructor is all a proof can be, and nothing has to be filled in.
That is one reason `Eq`'s `a` is a parameter (§10): were it an index,
`refl` would hold `a` as a field, and K would be lost.

**Structure eta.** A structure has one constructor, so a value `p` of a
structure type can only be that constructor applied to its fields: iota
may use `⟨p.1, p.2⟩` in place of `p`. (Nat has two constructors, and a
variable `n` could be either.)

```lean
example (p : Nat × Nat) :
    Prod.rec (motive := fun _ => Nat) (fun a _ => a) p = p.1 := rfl
```

### Eta before whnf

For a structure, iota has two ways to see the major premise as a
constructor: put it in whnf, to find its head, or take it apart by eta,
`p` as `S.mk p.1 p.2`, with no whnf at all. Usually both give the same
answer. But a term can be built whose whnf never ends: on such a major
premise, whnf first never finishes, and only eta gives an answer.

Such a term exists, and it is built from a proof. It uses `Acc`, from
§11, whose one constructor holds a function:

```lean
inductive Acc (r : α → α → Prop) : α → Prop
  | intro (x : α) (h : (y : α) → r y x → Acc r y) : Acc r x
```

Its recursor has one case, `c`, and one rule, read as a `match` like
`Nat.rec`'s:

```
Acc.rec c (Acc.intro x h)  ⇒  c x h (fun y p => Acc.rec c (h y p))
```

Take `loopAcc`, a proof of an `Acc` proposition whose whnf never ends
(how it is made is folded below). Use it to make a pair, and a function
that looks at a pair only through `Prod.rec`:

```lean
noncomputable def loopPair : Nat × Nat :=
  Acc.rec (motive := fun _ _ => Nat × Nat)
    (fun _ _ _ => (0, 0)) loopAcc    -- c ignores everything: (0, 0)

noncomputable def prodConst (p : Nat × Nat) : Nat :=
  Prod.rec (motive := fun _ => Nat)
    (fun _ _ => 1) p                 -- 1, whatever p is

-- the theorem: prodConst loopPair = 1
```

`c` ignores its arguments, but the rule fires only once `loopAcc` is in
whnf, as `Acc.intro x h`: so the whnf of `loopPair` needs the whnf of
`loopAcc`.

<details><summary>How loopAcc is made, and why its whnf never ends</summary>

This is a known construction, not something to spot: Coquand's paradox,
from Abel and Coquand, *Failure of Normalization in Impredicative Type
Theory with Proof-Irrelevant Propositional Equality* (2020). The Lean
version is adapted from the arena's `corner-cases/eta-struct-major.lean`
(ours: `tests/lean/EtaMajor.lean`). Below, each definition answers the
need left by the one before.

**The goal.** A proof of `Acc r 0`, with `r := fun _ _ : Nat => False`,
whose whnf never ends.

**The model: a loop without types.** In an untyped language, `Ω` does it:

```
δ := fun x => x x        -- apply x to itself
Ω := δ δ
  ⇒ δ δ                  (beta: x := δ)
```

`Ω` steps to itself, forever. Typed Lean forbids `x x`: `x` would need a
type `T` and the type `T → T` at once. The steps below get around that,
one need at a time:

| step | need | answer |
|---|---|---|
| 1 | a type whose members act as functions on it | `True'` |
| 2 | "apply `z` to itself", typed | `delta` |
| 3 | a `z` for which that loops | `omega`, by `propext` and `cast` |
| 4 | the loop | `Omega := delta omega` |
| 5 | make it a proof of `Acc r 0` | `loopAcc` |

**1. A type whose members act as functions on it: `True'`.**

```lean
def True' : Prop := ∀ A : Prop, A → A
```

A proof `z : True'` takes a proposition `A` and a proof of `A`, and gives
back a proof of `A`. The honest one is `fun _ a => a`. `True'` is itself
a `Prop`, so `A` may be built from `True'`: `z (True' → True')` takes a
function on `True'` and gives back a function on `True'`. (In `Type`
this fails: `∀ A : Type, A → A` lives in `Type 1`, so `A` cannot be it.)

**2. "Apply `z` to itself": `delta`.**

```lean
def delta : True' → True' :=
  fun z => z (True' → True') id z
```

Read `z (True' → True') id z` from the left: ask `z` for a function on
`True'`, offering `id` as the honest answer, then apply that function to
`z`. For the honest `z`, the answer is `id`, and `delta z ⇒ id z ⇒ z`:
no loop. A `z` that answers `delta` instead would give `delta z` again.

**3. A `z` that answers `delta`: `omega`.** `omega` must be a `True'`:
for every `A` and `a : A`, it returns a proof of `A`. It should return
`delta`, a proof of `True' → True'`, but that is a proof of `A` only if
`A = (True' → True')`. In `Prop`, that holds whenever `A` has a proof,
and `a` is one. Two tools make this a term.

`propext`, one of Lean's three axioms: propositions that imply each
other are equal.

```lean
axiom propext {a b : Prop} : (a ↔ b) → a = b
```

Def eq cannot see this: `(1 = 1) = True := rfl` fails, and `propext`
proves it. Two propositions that both have a proof imply each other
(each one's proof answers the other), so they are equal:

```lean
theorem tautext {A B : Prop} (a : A) (b : B) : A = B :=
  propext ⟨fun _ => b, fun _ => a⟩
```

`cast`, from Lean's library: an equation between types turns a value of
one into a value of the other. It is `Eq.rec`, written `h ▸ x`.

```lean
def cast {α β : Sort u} (h : α = β) (x : α) : β := h ▸ x
```

Together:

```lean
def omega : True' := fun A a => cast (tautext id a) delta
```

| term | type |
|---|---|
| `id` | `True' → True'` |
| `a` | `A` |
| `tautext id a` | `(True' → True') = A` |
| `delta` | `True' → True'` |
| `cast (tautext id a) delta` | `A` ✓ |

**4. The loop: `Omega := delta omega`.** Its whnf:

```
delta omega
⇒ omega (True' → True') id omega       (unfold delta, beta: z := omega)
⇒ cast (tautext id id) delta omega     (unfold omega, beta:
                                         A := True' → True', a := id)
⇒ delta omega                          (cast, by K)
```

The last step: `cast h delta` is an `Eq.rec` on `h`, and here
`h : (True' → True') = (True' → True')`, the same type on both sides.
`Eq` is a K target (above), so iota takes `Eq.refl` for `h` without
putting `h` in whnf (that whnf would stop at `propext`, an axiom), and
the `cast` is gone. We are back at `delta omega`. Lean's `#reduce Omega`
stops at its recursion limit.

**5. A proof of `Acc r 0`: `loopAcc`.** `Omega` is a `True'`, so given
`A := Acc r 0` and a real proof of it, it returns a proof of `Acc r 0`.
A real proof: `0` is accessible because nothing is below it (`r y 0` is
`False`, and `h.elim` turns `h : False` into anything).

```lean
def loopAcc : Acc (fun _ _ : Nat => False) 0 :=
  Omega _ (Acc.intro 0 fun _ h => h.elim)
```

The whnf of `loopAcc` unfolds `Omega` first, which is step 4, and never
reaches `Acc.intro`.

Nothing ever computes a proof, except the kernel when a recursor takes
one apart: here `Acc.rec`, building data in `loopPair`.

</details>

(`noncomputable` is for Lean's compiler, which makes code for `#eval`;
the kernel ignores it.)

The whnf of `loopPair` is the whnf of its `Acc.rec`, which needs the whnf
of `loopAcc`: it never ends. Eta needs none of it:

![Eta before whnf: loopPair is never put in whnf](figures/eta-first.svg)

So when the major premise's type is a structure, iota uses eta at once,
and does not put the major premise in whnf. The answer is the same either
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

### Structures in def eq

Structure eta is a rule of def eq too, one of its last rules (§8): `p ≡
S.mk a b` when `p.1 ≡ a` and `p.2 ≡ b`, for any `p` of the structure
type. def eq tries it when one side is a constructor applied to its
fields (`try_eta_struct`).

When both sides are variables, `p ≡ q`, neither is `S.mk …`, and that
rule does not start. But some types have only one value, and then any
two terms of the type are equal: they are *unit-like*. Lean 4.35 knew
only structures with no fields, like `Unit`. Lean's master kernel
(lean4#15372), and cxxlean, know two more kinds: a structure whose every
field is a proof or of a unit-like type, once the parameters are put in;
and a function type into a unit-like type (`α → Unit`).

```lean
structure Foo (A B : Type) where
  foo : B
  bar : Unit
  baz : True
  barf : A = B
```

![Foo Nat Unit is unit-like, and why p ≡ q](figures/unit-like.svg)

The parameters are put in first: `Foo Nat Unit` is unit-like, and `Foo
Nat Nat` is not. Like a C++ template, `Foo` is a family of types, and
whether one of them has a single value depends on its arguments. So the
kernel works it out on the type, every time (`is_unit_like`,
`src/defeq.cpp`), and cannot keep it as a flag on the declaration.

*You might ask: is this a new rule of the theory?* No. As the lower half
of the figure shows, structure eta and proof irrelevance already prove
`p ≡ q`; unit-like only lets def eq find it from two variables. For a
function type the same holds by eta: `p ≡ fun x => p x`, and `p x ≡ q x`
because their type is unit-like.

**Still missing:** three things the same frame has to stretch to: quotients, literals, nesting (§13 to §15).

## 13. Quotients

*special cases › Quot*

Three more things Lean needs stretch the same frame, declare, use,
compute. The first is a type that inductive types cannot describe.

### The goal

Take a type and a rule for when two elements count as the same, and make
a new type in which they *are* the same. Parity: the naturals, with "same
remainder mod 2", give a type with two values.

```lean
def sameParity (a b : Nat) : Prop := a % 2 = b % 2
def Parity := Quot sameParity
```

![Parity: the naturals in two classes](figures/quot.svg)

An inductive type cannot say "`mk 1` and `mk 3` are the same value", so
`Quot` is built into the kernel. The export declares its four constants,
and the kernel checks that they are exactly its own (`src/quot.cpp`).

### Four constants and two rules

In the frame of §10 to §12: `Quot` is *declared* by four constants, which
the kernel checks against its own; it is *used* through `Quot.lift` and
`Quot.ind`; and those two *compute* by two rules.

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

![whnf of isOdd (Quot.mk _ 3)](figures/quot-lift.svg)

Without the rule, `Quot.lift` would be as good as an axiom: nothing could
compute through it.

## 14. Literals

*special cases › literals*

The second is numbers. `Nat` as an inductive type is right, but far too
slow.

`5 ≡ succ (succ (succ (succ (succ zero))))`. Written that way, `2^64`
would not fit in memory, so a term may hold a *literal* instead: a
`NatLit` node with the digits, `5`. It means the same as the
constructors. A `StrLit`, `"abc"`, likewise means
`String.ofList ['a', 'b', 'c']`.

![The literal 5, opened one layer](figures/literal.svg)

Every rule that looks for a constructor opens a literal one layer when it
needs to, and no further:

| question | with a literal |
|---|---|
| infer | `5 : Nat` |
| iota | `Nat.rec … 5` sees `succ 4`, and 4 stays a literal (§12) |
| def eq | `5 ≡ succ x` when `4 ≡ x`; `0 ≡ Nat.zero`; two literals by their digits |
| whnf | `Nat.succ 4` becomes `5` |

That is enough to be right. It is not enough to be fast: computed this
way, `2^64 % 7` unfolds `Nat.pow` and `Nat.mod` layer by layer, and never
finishes. The official kernel computes Nat arithmetic on literals with
GMP; design.md explains how cxxlean does that safely.

The rules mean something only if `Nat` is the type above. So before using
a literal, the kernel checks that `Nat`, `Nat.zero` and `Nat.succ` have
exactly that shape, as it checks `Eq` for `Quot`. In the frame: `Nat` is
declared as usual, used through literals, and computed on with them, one
layer or, for arithmetic, all at once.

## 15. Nested inductive types

*special cases › nested*

Last, a type that holds itself inside another inductive type, like a
tree whose children are a `List` of trees:

```lean
inductive Tree
  | node : List Tree → Tree
```

§10 and §11 check a block whose types appear in fields as themselves:
`Tree`, or `Tree → Tree`. Here `Tree` appears inside `List`, a type
outside the block, and none of those rules says whether that is safe,
nor what `Tree.rec` should look like.

### The idea: write List out by hand

Copy `List`'s definition for `Tree`, putting `α := Tree`, under a new
name `ListTree`. `Tree` and `ListTree` then form an ordinary mutual
block, and §10 and §11 apply to it:

![A nested inductive type, copied into a mutual block](figures/nested.svg)

The copy only explains the check: the user wrote `List Tree`, and the
recursors must say `List Tree` too. Lean prints them with two motives, the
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

### A member with no name

So the kernel needs the block's second member without its name
`ListTree`. cxxlean keeps the block's members in a table, each as a head
constant and its parameters (`Member` in `src/inductive.cpp`):

| member | head | parameters | constructors |
|---|---|---|---|
| 1 | `Tree` | (none) | `Tree.node` |
| 2 | `List` | `Tree` | `List.nil`, `List.cons`, at `α := Tree` |

A field's type is a member of the block when its head and parameters
match a row (`is_valid_ind_app`). The field of `Tree.node` is
`List Tree`: head `List`, parameter `Tree`, so row 2. The checks run as
on `ListTree`, but every place reads `List Tree`, and `Tree.rec` comes
out with `motive_2 : List Tree → Sort u` directly.

The official kernel does give the copy a name, `_nested.List_1`. It
adds that declaration while the block is checked, writes `_nested.List_1`
for `List Tree` in `Tree.node`, and renames it back in the recursors
afterwards. The name shows in its error messages (below).

<details><summary>Why a temporary name is a risk</summary>

The export contains the recursors' rules as Lean made them, and the
kernel compares them with its own. In the arena's test
`bad/bugs/nested-name-capture`, a rule of the nested type `Shadow` calls
`_nested.Cov_1.rec`, the temporary recursor: while the block is checked,
that is the right recursor, and the rule passes. Then the block is
admitted, the temporary names are gone, and a later declaration of the
file takes the name `_nested.Cov_1.rec`. The admitted rule now calls
that declaration, and the file proves `False`. The official kernel
rejects the file; four other checkers accepted it. cxxlean makes no
temporary names, so a rule can only call names that stay.

</details>

### Finding every copy

The kernel scans the constructors of the block for a type `I Ds`, where
`I` is an inductive type outside the block and its parameters `Ds`
mention the block, and adds a copy for each. The copies' constructors are
scanned too, so one nesting can lead to another:

```lean
inductive T3
  | node : List (Option T3) → T3
```

- `T3.node` holds `List (Option T3)`: copy `List` with
  `α := Option T3`.
- That copy's `cons` holds an `Option T3`: copy `Option` with
  `α := T3`.
- Its `cons` also holds `List (Option T3)`, already a member: no new
  copy. (Copying it again would never end.)

`T3.rec` has three motives: `T3`, `List (Option T3)`, `Option T3`.

### Legal by copying

The rule: **a nested type is legal when its copy is a legal mutual
block.** To judge one, write the copy by hand and apply §10.

**Positivity.** `Wrap` holds a function to `False`:

```lean
inductive Wrap (α : Type) : Type
  | mk : (α → False) → Wrap α
inductive C : Type
  | node : Wrap C → C
```

The copy, by hand:

```lean
mutual
inductive C : Type     | node : WrapC → C
inductive WrapC : Type | mk : (C → False) → WrapC
end
```

`C` is left of an arrow in `WrapC.mk`'s field: this is `Bad` of §10.
Lean (its message names the official kernel's copy):

```
(kernel) arg #1 of '_nested.Wrap_1.mk' has a non positive
occurrence of the datatypes being declared
```

(Without `: Type` on `Wrap`, Lean puts `Wrap` in `Prop`, as its field
is a proof. The copy then fails another rule of §10, before positivity:
`(kernel) mutually inductive types must live in the same universe`.)

**Only parameters are copied.** `F`'s argument is an index:

```lean
inductive F : Type → Type
  | mk : F Nat
inductive A : Type
  | node : F A → A
```

A copy fills in a parameter (`α := Tree` above), which is the same in
every constructor. An index differs between constructors (`mk` gives
`F Nat`), so there is no copy of `F` for `A`. The field `F A` then holds
`A` as an argument of a type outside the block, not at the far right,
and positivity (§10) rejects it:

```
(kernel) arg #1 of 'A.node' contains a non valid occurrence of
the datatypes being declared
```

**The copy must stand alone.** Here `List`'s parameter mentions a field:

```lean
inductive B : Type
  | node : (n : Nat) → List (Fin n → B) → B
```

By hand, the copy would be

```lean
inductive ListFinB
  | nil  : ListFinB
  | cons : (Fin n → B) → ListFinB → ListFinB
```

and `n` is not bound there: it was a field of `B.node`. The copy cannot
be written, so this is the one condition checked while copying:

```
(kernel) invalid nested inductive datatype 'List', nested inductive
datatypes parameters cannot contain local variables.
```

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

[design.md](design.md) takes it from here.
