# How cxxlean was designed

[tutorial.md](tutorial.md) ends with a kernel that gives the right answers
slowly, in a lot of memory, and never finishes some proofs. This is what
was changed after that, and why, in two parts: how it got fast and small
(§1 on), and how the code itself got better: easier to read, to debug and
to keep right (Q1 on). Each part is in the order it was done. Each change
was measured against the one before, on one core; the numbers are from the
commit that made it. "Init" is Lean's `Init` library; "the arena" is the
[Lean Kernel Arena](https://arena.lean-lang.org/)'s 207 tests (208 from 10
November 2026). Where a decision was mine, it says so. What changes from
now on is in [changelog.md](changelog.md).

# Part 1. Fast and small

One choice was there from the start: the export is read in 4 MiB chunks,
not mapped into memory. The arena measures the peak resident memory,
which counts the pages of a mapped file: Init peaks at 519 MB mapped,
213 MB read in chunks. (The official checker reads it as a stream too.)

## 1. Drop a declaration's terms after it

Every term the checker makes is a new node at the end of the table, and
none is ever deleted: Init peaks at 7.4 GB.

But a declaration is made only of the export's own nodes. Once it is
checked, nothing made while checking it is needed again:

```
before:  [ export's nodes | made while checking d ......... ]
                          ↑ mark
after:   [ export's nodes ]          cut back to the mark
```

So `check_decl` notes the table's size before each declaration, cuts the
table back to it afterwards, and empties the caches.

Init: 7.4 GB → 448 MB.

## 2. Tables that do not allocate

instantiate, abstract and instantiate_lparams each remember what they
have done, per node. They used a `std::unordered_map` built afresh for
every call: one `malloc` per entry, one `free` when it went away. perf put
45% of Init's time in malloc and free.

Now each walk keeps one table from call to call: open addressing, with all
entries in one array. Emptying it bumps a generation number; entries of
older generations count as empty. Later every cache moved to the same
table (`IdxMap`, `src/idx_map.hpp`).

Init: 254 s → 92 s; later, for the caches, 24 s → 19 s.

## 3. Arithmetic with GMP, but only for Lean's own functions

Without fast arithmetic, `2^64 % 7` never finishes (tutorial, §14). The
official kernel computes `Nat.add`, `Nat.div`, ... on literals with GMP,
whenever the constant has that name. So an export may define its own
`Nat.add`, and with it prove `4 = 0`: the kernel goes by the name, not the
definition.

The hard part is checking, in detail, that an export's definition is the
function GMP computes. So I chose not to check that at all: use GMP only
where the definition is exactly Lean's own, the one the official kernel's
code is written for. To tell whether it is, Claude proposed a
*fingerprint*: a SHA-256 hash of the definition and of everything it uses,
recursively:

```
fp(Nat.div) = SHA-256( name, type, value,
                       fp(Nat.div.go), fp(Nat.sub), ... )
```

A forged `Nat.div.go` changes the fingerprint of `Nat.div` too. Names are
hashed, or else `Bool.true` and `Bool.false` could be swapped; a theorem's
proof is not, since it never computes. The fingerprints of Lean 4.34.1,
4.35.0-rc4 and 4.35.0 are in `src/nat_fingerprints.inc` (4.35.0's are those
of rc4). A function that does not match is simply unfolded, slowly, as
before.

## 4. Hash-consing

```lean
(fun x => f x x) a     -- after beta: f a a
```

The checker builds terms like `f a a` over and over, each time as new
nodes, so a cache keyed by node never finds the earlier copy. Hash-consing
makes `push` look first for a node with the same content, and return it:

```
push(App f a)  →  an App f a made before?  return it
               →  otherwise, a new node
```

Equal content now means equal index, and every cache finds a term however
often it is rebuilt.

Only the nodes made during the current declaration go in the index, and
it is emptied with them. The export's own nodes stay out: the exporter
has already made them unique, and indexing them would cost about 8 bytes
for each of Mathlib's 105M nodes, 0.8 GB that never goes away.

Arena: `discarded-argument-match` from a timeout to 0.96 s. The index
started at 16 bytes a slot; at 8 (the node, and 32 bits of its hash), the
arena's `app-lam` went from 4.0 to 2.7 GB.

## 5. Nested inductives without new names

For a nested inductive, the official kernel makes a copy, names it
`_nested.List_1` (tutorial, §15), and renames everything back afterwards.
A file may declare that name itself; the arena's `nested-name-capture`
tries to.

cxxlean gives the copy no name. The term `List Tree` itself is the second
member of the block, and its recursor comes out exactly as Lean prints it,
with nothing to rename back and no name to take.

## 6. Ask the official kernel

Four `grind` proofs in Init would not finish. We have a reference, the
official kernel, so my idea was to look first at what it does: count how
many definitions each kernel unfolds for one declaration, and compare.

```sh
SMOKE_ONLY=name build/infer_smoke FILE.ndjson   # cxxlean
lean tools/kernel_unfolds.lean                  # the official kernel
```

| | cxxlean | official |
|---|---|---|
| unfolds, Init's four grind proofs | 238,000 | 6,716 |

That found two gaps:

* **Eager mode.** grind writes the arithmetic it needs computed as
  `eagerReduce (Eq.refl true)`. The official kernel compares such an
  argument in *eager* mode, where def eq computes Nat terms with GMP even
  when they contain variables. With eager mode: 6,945 unfolds, and every
  declaration of Init checked, at 293 MB instead of 734.
* **Structural equality first.** The official def eq first asks whether
  the two terms are the same, node by node. Hash-consing joins only the
  terms made in one declaration, so a term made while checking and an
  equal one from the export had different indices, and cxxlean went on to
  compute; on the arena's `let-fold`, that meant a tree of 2^16 leaves the
  official kernel never looks at. Now step 1 of def eq compares node by
  node, with a 32-bit structural hash to reject most unequal pairs at
  once.

## 7. Collecting garbage inside a declaration

Two arena tests, `magma-list-pair-n21` and `-deep-n36`, are `decide`
proofs that compute for millions of steps. Each step makes a new term and
leaves the last behind, and §1 frees nothing until the declaration ends:
5 GB, and cxxlean declined. (The official kernel needs 4 and 8 GB on
them: its caches hold their terms for the whole declaration.)

We measured it: at the head of whnf's loop, the current term reaches only
4% of what the loop has made. The rest can go.

```
whnf(e):
  mark = table size               ← a region starts
  loop:
    collect: keep what t reaches  ← at the loop's head
    t = one step of t
```

Why this is safe without reference counts: the loop's callers hold only
terms older than the mark, which are never touched; and at the loop's
head every step has returned, so `t` is the only term of the region still
in use. Of the nodes after the mark, keep what `t` reaches, move them down
in their old order (a child still comes before its parent), and drop the
rest. Nested loops each do this for their own region, like a stack. The
same argument holds when infer returns: only the type is needed.

```
before:  [ older | mark | made by the loop ............ ]
                          ↑ t reaches a few
after:   [ older | mark | kept ]
```

Dropped nodes must also leave the hash-consing index (`src/collect.cpp`,
Knuth's Algorithm R for deleting with linear probing).

pair-n21: 5 GB, declined → 568 MB, accepted. deep-n36: 5 GB, declined →
320 MB, accepted.

Collection waits for 4M new nodes, then for as many as the last collection
kept, so that each new node pays a constant share of the work. (A 1M
threshold used less memory, deep-n36 174 MB against 402, but was 9%
slower. Memory is not this checker's first goal.)

**Cache entries** were at first dropped whenever their key or value was.
On the arena's `reachability`, a breadth-first search run by `decide`,
this took 28 minutes (the official kernel: 20 s): the search asks for the
whnf of the same subterm again and again; the subterm lived on, but its
whnf, held only by the cache, was dropped at every collection and computed
again. Now a kept key keeps its value (an *ephemeron*):

```
key kept     →  value kept, even if nothing else holds it
key dropped  →  entry dropped: nobody can ask again
```

reachability: 28 min → 14 s.

## 8. Do it the way the official kernel does

After §7, the profiles showed almost nothing but node making. Most of it
was work the official kernel avoids, one way or another:

| change | before → after |
|---|---|
| beta puts all the arguments of `(fun x y z => b) a c d` in with one walk over b, not three | Init 50 → 37 s |
| a constant's value at given levels is made once per Const node (`lparams_of`) | Init 37 → 31 s |
| a node's fields are hashed in one go, not one after another | Init 31 → 27 s |
| whnf_core results are cached by node, as in `m_whnf_core` | deep-n21 2.8 → 1.6 s |
| a run of binders is opened in one walk, in infer and in def eq | Init 19 → 17 s |
| has-fvar and the loose bvar range live in the node's 2 bytes of padding, not in side tables over every node | Init 281 → 243 MB |
| checking runs on a thread with a 1 GiB stack (the arena's `app-lam` nests 4000 lambdas) | no crash |

## 9. A test build

Collection reuses the indices of dropped nodes; a mistake there is silent:
the checker just checks the wrong term. A separate build makes such
mistakes stop the program: dropped nodes stay in the table, marked dead,
and every read checks; the shortcuts are checked against their
definitions; the caches can be switched off, and no verdict may change;
and (my idea) each hand-written hash table keeps a `std::unordered_map`
beside it as the reference answer, at no cost to the normal build. Each
check was tested by planting the bug it should catch. Details in
[testing.md](testing.md).

## 10. Bugs found by real libraries

* **Cedar was rejected.** Its `Value` type is nested through a map whose
  constructor holds a `List.{max u v}`. Making the copy puts in u = v = 0;
  the official kernel then writes the level `0`, while cxxlean wrote `max
  0 0`. Equal levels, but recursors are compared node by node, so the
  generated one differed from the export's. Level instantiation now
  simplifies a max it rebuilds, as the official one does.
* **reachability** took 28 minutes: §7.

## 11. Twelve-byte nodes

App makes up 85.5% of Mathlib's 105M nodes and needs only two fields,
function and argument; but every node had room for Let's four: 20 bytes.
Now:

```
kind | brackets | facts (2 bytes) | a | b       12 bytes

App      a: function     b: argument
Lam, Pi  a: type         b: body
Let      a: type         b: → value, body   in Export::extra
Proj     a: structure    b: → name, index   in Export::extra
Const    a: name         b: → levels        in Export::extra
```

A binder's name no longer fits, and is not kept. Of the three plans
considered, this one costs next to nothing and saves two fields outright:
the kernel never looks at the name (`fun x => x` and `fun y => y` are the
same term). The others each cost something: a field moved out of the node,
or a side table to look up.

Fields were already read by name, with the official kernel's names
(`app_fn`, `binding_domain`, `let_value`, ...), never by position (`n.a`,
`n.b`). That was designed together, early on, from a principle of mine:
code must be easy to read, to understand and to maintain, and a field
called `.a` is none of these. It paid off here. Only the few functions
that know where a field is had to change; the rest of the checker did not.

| | 20 bytes | 12 bytes |
|---|---|---|
| arena | 103 s | 94 s |
| Init | 17.2 s · 225 MB | 16.5 s · 188 MB |
| Mathlib | 993 s · 4.59 GB | 1004 s · 3.61 GB |

## 12. Arguments without allocating

`get_app_args`, which gives the arguments of `f a b c` in order, returned
a `std::vector` each time: whnf, def eq and infer call it millions of
times, and malloc and free were again near the top of the profile. Now up
to 16 arguments sit on the caller's stack. And whnf_core no longer
collects the arguments when the head does not move: that path never used
them.

| | before | after |
|---|---|---|
| Init | 17.3 s | 15.0 s |
| arena perf tests | 102 s | 93 s |
| Mathlib | 1004 s | 763 s |

(The two Mathlib runs were hours apart, on cores that were not equally
idle; the other libraries gained 13 to 16%.)

## 13. Skip what has no universe parameter

`instantiate_lparams` sets a definition's universe parameters, `u` in
`List.{u}`, each time the definition unfolds at new levels. It walked
every node of the value and looked each one up in its memo, even the many
nodes that mention no parameter. The official kernel keeps a flag in each
node, `has_param_univ`, and skips those. It once seemed to cost a byte
per node; it fits in the 2 bytes of §8, as one bit taken from the loose
bvar range (ranges from 16383 up move to the side table, as larger ones
did). The test build walks every node a second time and checks that the
result is the same term.

| | before | after |
|---|---|---|
| Init | 68.9 | 67.2 |
| cslib | 635 | 615 |

(Billions of cycles on one core, the best of a few runs: the machine
was shared, and wall-clock times varied by more than the change.)

## 14. The hash-consing index keeps its size

The hash-consing index (§4) is emptied after each declaration, and it
used to go back to 1024 slots. A declaration that makes a million nodes
then doubles it eleven times, and each doubling moves every node into a
fresh table: on cslib that was 7.6% of the time, more than looking nodes
up. Now the index starts at the size the last declaration needed.
Declarations in a row are often alike; and since that size follows the
last declaration, a huge one is not cleared again after every small one.

| | before | after |
|---|---|---|
| Init | 67.2 | 65.0 |
| cslib | 628 | 604 |

(Billions of cycles, as in §13.)

## 15. Reading faster

Reading a number checked at every digit whether the next one would
overflow 64 bits, a division each time: 12% of reading. A number of up to
19 digits always fits, and one of 20 fits if, as a string, it is at most
`18446744073709551615`; so the digits are now read without checks.
Reading Std: 15.0 → 14.3 billion cycles. (Reading is 5 to 15% of a
library's time; Mathlib's takes 41 s.)

Looking up a member by its key was another 20%. Keys are a few letters,
and comparing them in place is quicker than the call to `memcmp` that
`==` on two strings makes; and of the kinds of expression record, the
reader now tries the application first, as 85% of the nodes are
applications. Reading Std: 14.3 → 12.0 billion cycles.

§13 to §15 together, before and after run one after the other on a quiet
machine:

| | before | after |
|---|---|---|
| Init | 15.8 s | 14.8 s |
| Std | 28.4 s | 26.5 s |
| Cedar | 34.7 s | 33.7 s |
| cslib | 160 s | 150 s |
| Mathlib | 937 s | 803 s |

In cycles, Mathlib's gain is 8% (3482 → 3205 billion); the rest of the
wall-clock gap is the machine. reachability and con-leche, which spend
their time computing rather than unfolding polymorphic definitions, did
not change.

## 16. Structure eta before whnf

iota needs the major premise as a constructor, so it computed it first,
and tried structure eta only when that gave none. But a proof need not
have a whnf. Two of the arena's corner cases take apart a pair and a
proof of `True ∧ True` whose computation goes through a proof built from
Coquand's paradox, and never ends; checking them never ended either, as
on the official kernel. When the major premise's type is a structure,
eta now comes first, and the major premise is not computed. And eta now
applies to propositions whose recursor eliminates into any Sort, such as
`And` (the official kernel's lean4#15371).

The official kernel goes further: it never computes a major premise that
is a proof. Claude proposed not to follow it, and I agreed: a proof that
computes to `Acc.intro` would then leave `Acc.rec` stuck, and a true
equation unproved. `tests/eta_test.cpp` has the three cases; on the old
order it runs into its 30 s limit. Of the 30 corner cases, three change:
the two above and `eta-struct-major-and`, all now accepted.

## 17. Check an application's arguments in one walk

Checking `f a b c`, infer took one argument at a time, as the official
kernel does: the type of `f a`, then of `f a b`, each made by putting
one argument into the rest of f's type. A function with n arguments
had the rest of its type made n times. When only inferring, the official
kernel already walks down the Pis once and puts all the arguments in at
the end (§8); checking now does the same, and for each argument makes
only its domain, with the arguments before it put in. The checks are the
same ones, in the same order.

| | before | after |
|---|---|---|
| Init | 55.4 | 52.7 |
| Std | 98.2 | 92.7 |
| cslib | 562 | 516 |

(Billions of cycles, as in §13.)

## 18. Nat literals as numbers, not digits

A Nat literal arrives in the file as decimal digits, and `nat_lits` kept
it that way. Every operation on literals then paid for the encoding
twice over: `set_str` for each argument, `get_str` for the result. On
small numbers that costs nothing; on the arena's gf3-matrix-product it
was everything. That test multiplies 781x781 matrices over GF(3),
bit-sliced into Nat literals of 609961 bits; checking it took 494 s and
7.8 GiB, against the official kernel's 3.1 s and 3.7 GiB. Almost all of
our time was inside GMP, and almost none of it was the test's own
arithmetic.

For one number of that size, measured here:

| | decimal | hex | raw bytes | a GMP number |
|---|---|---|---|---|
| one literal takes | 183617 B | 152491 B | 76246 B | 76248 B |
| one operation | 11.9 ms | 0.61 ms | 0.33 ms | 0.010 ms |

An operation reads two arguments and writes one result; the xor between
them takes 0.003 ms. Decimal is the slow one because ten is not a power
of two: GMP converts by repeated division, which is where the profile's
`mul_basecase` and `sbpi1_div_qr` time went, not in the test's
multiplications. A power-of-two base is a regrouping of bits and is
linear; keeping the number as GMP already keeps it needs no conversion
at all.

Claude found the cause and proposed the raw bytes; I asked whether hex
would do, which is how that column came to be measured. It would have
fixed most of it, but the last column converts nothing, takes the least
room and is no harder to write, so `nat_lits` now holds `mpz_class`.
The file is still decimal, read once into a number. Hash-consing hashes
the limbs and compares with `mpz_cmp`. Fingerprints (§3) are still taken
on the decimal form, so `nat_fingerprints.inc` stays valid; the literals
in those definitions are 0 and 1.

| | before | after | official kernel |
|---|---|---|---|
| gf3-matrix-product | 494 s, 7.8 GiB | 4.2 s, 3.3 GiB | 3.1 s, 3.7 GiB |
| Init | 12.6 s, 186 MB | 12.5 s, 186 MB | |

## Tried, or considered, and not kept

* The hash-consing index at 3/4 full instead of 1/2: app-lam 0.5 GB
  smaller, but 13% slower, and beta-ladder worse on both counts.
* Keeping the index's insertion order when it grows, to simplify deletion:
  random reads made app-lam 30% slower.
* Compiler options: link-time optimization was 3 to 7% slower;
  `-march=native` made no difference; profile-guided optimization gained
  about 5% on the library it was trained on, too little for shipping
  profiles with the source.
* Collecting at 1M, 2M or 16M new nodes instead of 4M (§7): on
  reachability, 19 s, 14 s and 10.5 s against 11 to 13 s, at 130, 220
  and 880 MB against 380 MB. 4M stays.
* Shrinking a memo table (IdxMap) back after a small use, so that a small
  walk does not probe a large table: 5% more cycles, from growing it again.
* Not looking up a bound variable in instantiate's memo, as it is quicker
  to work out again: 1% fewer instructions, no fewer cycles.
* Keeping the types of closed export terms from one declaration to the
  next. A term many declarations use has one export id, and its type does
  not depend on which declaration asks; but its type is made in the
  declaration, and dropped with it. A side table kept each type in an
  entry of its own, with export ids and positions in the entry, and
  rebuilt it on a hit. 83% of lookups hit, yet Init gained 4% of its
  cycles for 22% more memory, and cslib 0.4% for 234 MB more: most of
  what was looked up was cheap to infer again. (A first count had put the
  repeated work at 16%, but its own bookkeeping was inside what it timed.)

# Part 2. Code quality

Changes to how the C++ is written, for the people who read, debug and
maintain it. They are not meant to change what the checker does; when one
turns up a mistake, as Q1 did, the fix comes with it. The principle is
mine, from the start: code must be easy to read, to understand and to
maintain (§11).

## Q1. Types that say what a value is

When reviewing the code, I noticed that `check` and `infer` are easy to
mix up: both take an `Idx`, and nothing stops a call of infer on a term
straight from the file, which only check may take. The cause is wider.
One type, `Idx`, stood for an expression, a name, a level and a
declaration index, checked or not; so a signature did not say which, and
the compiler could not catch one passed for another. It is §11's
principle again: as a field called `.a` says nothing, neither does a
value that is always an `Idx`. I asked for a way to forbid inferring
anything before it is checked, and Claude proposed types; then, at my
request, Claude reviewed the code for more of the same, and of those
found I thought the names mattered most.

* A declaration's terms are `Unchecked`. They become an `Idx` through
  `check`, or through `type_of` / `value_of` once their declaration is
  admitted; `as_written()` reads them as data, to compare or hash.
* Names are `NameIdx` and declaration indices `DeclIdx`, enum classes;
  `std::to_underlying` (hence C++23) reads the number back, in the
  low-level code only.

It paid off at once: fitting the code to `Unchecked` caught two flaws,
one of them an ill-typed constructor that had been accepted. The commits
that made these changes have the details.

## Q2. Caches named by a CacheId

The checker has seven caches (the type of a term, its whnf, pairs found
equal, ...). Two events change what an `Idx` stands for: check_decl drops
the terms a declaration made, and compaction moves the terms still needed
down the table. Every cache must follow both. Each cache was a member of
its own, and was listed by hand in five places: reset, compaction's walk
over the answers, relocation, the total size, and switching the caches
off in the test build. A cache left out of reset or relocation would keep
answers about terms that are gone, and give them to the new terms at the
same `Idx`: a wrong answer, which could make the checker accept a wrong
proof. Claude found this when reviewing the code. The keys were made in
three ways, too (one node; a node and a tag; an unordered pair), and
compaction took them apart again far from where they were made.

I asked for the caches to be one table looked up by name,
`find<WHNF>(e)`; as I thought there was only one checker, I suggested a
global object. There are several (main, the tests and the tools each make
a `TypeChecker`), so the table is a member: `Caches` (`src/cache.hpp`), an
array of `IdxMap` indexed by `CacheId`. Each `CacheId` has a key kind,
known when compiling, so `find<CacheId::Whnf>(e)` takes one term,
`find<CacheId::LParams>(c, tag)` a node and a tag, and a call of another
shape does not compile. Reset and relocation walk every `CacheId`, so a
new cache cannot be left out. When I asked why compaction looped over the
caches itself, taking the keys apart moved into `Caches` too, next to
making them.

Instructions and peak memory on Init and the arena tests stayed the same;
the hot functions compile to the same machine code, except
infer_type_core, which grew by 28 instructions.

## Q3. The GMP functions named by a GmpOp

The kernel computes fourteen Nat functions with GMP when their arguments
are literals (`Nat.sub 5 3` is 2 at once), but only for the declarations
whose fingerprint is Lean's own: a forged `Nat.add` could prove `4 = 0`.
The function was a number, which meant three things kept apart by hand: a
table of names, the cases of a `switch` that computes, and the table's
length, 14. Someone inserting a name in the middle of the table would
have the fingerprint of `Nat.sub` checked, by name, and `case 1` compute
what was now another function: `5 - 3` would be 15, with no error, and
`decide` could prove something false. Claude found this when I asked for
a second review along the lines of Q2.

Each function is now a `GmpOp`, and its name, its trust and its
computation are all found by the op. A `GmpOp` without a name does not
compile, and one missing from the `switch` is warned about. The
fingerprints Init gives are the same as before, and so are the time and
memory; computing the wrong thing for `Nat.sub` makes the arena's good
`nat-lit-sub` fail.

The same review found that whether a function is trusted was an `int`, 0
not yet checked, 1 Lean's own, 2 not; while next to it, the state of a
fingerprint was 0 not yet, 1 being computed, 2 done. A 2 that means "no"
in one and "done" in the other is easy to swap, and in the first it is
the line between trusting a forged `Nat.add` or not. They are now two
enums, `Known` (NotYet, Yes, No) and `FpState` (NotYet, Computing, Done).

## Q4. One place for what lies beside the nodes

A node keeps some of its fields in tables beside the node table: a
`Const`'s levels and a `Let`'s value in `Export::extra`, a `NatLit`'s
digits in `nat_lits`, an `FVar`'s type in `locals_`, and, per node, its
wide loose-bvar range and its structural hash. Two places drop the nodes
past a mark, `truncate` (after a declaration) and `compact` (inside one),
and each cut these tables back by its own copy of the same five lines. A
new side table added to one copy and not the other would keep entries for
nodes that are gone, and give them to the next node at the same `Idx`.
Both now call `drop_side_tables(mark)`.

The memo of `is_equal`, the pairs of terms found equal, is the one cache
that is not in `Caches` (Q2): it belongs to `Exprs`, which `Caches` is
built on. Its key, `(a << 32) | b`, was made in `is_equal` and taken apart
in `compact`, by hand in each place. A slip there would leave a pair
"equal" after its terms moved, and `is_equal` is what checks that an
exported recursor is the one the kernel builds: a forged recursor could
pass. It now uses `pair_key` and `pair_nodes`, which moved from
`cache.hpp` to `idx_map.hpp` so that both can use them, and `cache.hpp`
says where this memo lives. `pair_key` puts the smaller node first, so a
pair found equal is found in either order.
Claude found both in its second review of the code.
