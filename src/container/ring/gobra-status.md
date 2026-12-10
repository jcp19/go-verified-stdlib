# Gobra verification status of container/ring

This file is the honest inventory of what is actually proven. A member counts
as **verified** only when it carries a real contract, has no `trusted`
annotation, no `requires false`, and no `assume` anywhere on its path.

**Every member of the package is verified**, including all three documented
cases of `Link` and, through it, `Unlink`. There is no `trusted` member and no
`assume` anywhere in the package or its tests.

This targets Gobra `master` at viperproject/gobra@eba3d1c (December 2026), with
Z3 4.16.0. See "Gobra version" below for what that took, and for a Gobra bug
that currently makes the command-line tool hang on this package.

## Members of the package

| Member | State | Notes |
| --- | --- | --- |
| `(*Ring).init` | verified | private; lazy initialization of the zero value |
| `(*Ring).Next` | verified | |
| `(*Ring).Prev` | verified | |
| `(*Ring).Move` | verified | doc-faithful `Wrap(i+n, len(rs))`, via `stepIsWrap` |
| `New` | verified | ghost results carry the ring it built |
| `(*Ring).Len` | verified | |
| `(*Ring).Do` | verified | closure specification `VisitSpec` / `Visitor` |
| `(*Ring).Link` | verified | all three cases: `s == nil`, `s` on another ring, `s` on the same ring |
| `(*Ring).Unlink` | verified | the same-ring case of `Link`, with `s` n+1 elements ahead |

## Ghost members

| Member | File | State |
| --- | --- | --- |
| `Mem`, `ElemSet` | spec.gobra | predicate; opaque pure function |
| `IsInit`, `Size`, `Wrap`, `step` | spec.gobra | verified |
| `Visitor`, `VisitSpec` | spec.gobra | verified |
| `wrapShift`, `wrapNeg`, `wrapSucc`, `stepIsWrap` | lemmas.gobra | verified |
| `mulStep`, `mulSucc`, `linContra`, `divUnique`, `divIdentity`, `modUnique`, `modShift`, `modPred`, `modSucc` | lemmas.gobra | verified |
| `LemmaElemSetConcat`, `LemmaElemSetSingle`, `LemmaElemSetCard`, `LemmaDistinct`, `LemmaNotElem`, `LemmaDistinctCard`, `LemmaElemSetOnly`, `idxEq`, `cardSplit`, `cardJoin` | lemmas.gobra | verified |
| `memDisjoint`, `spliceSets`, `spliceRead`, `spliceReadV` | lemmas.gobra | verified |
| `cutRead`, `cutReadV`, `keptRead`, `keptReadV`, `cutSets`, `notKept`, `cutFacts`, `cutSplit` | lemmas.gobra | verified |
| `LemmaRotate`, `rotSets`, `rotRead`, `rotReadV` | lemmas.gobra | verified |

`Mem`, `ElemSet`, `IsInit`, `Size`, `Wrap`, `Visitor`, `VisitSpec` and the
`Lemma*` functions are exported because they appear in exported contracts or
are meant for clients (`LemmaRotate` re-roots a ring; `LemmaElemSetSingle` and
`LemmaDistinct` are what a client needs to fold or open `Mem` for itself). The
lower-case lemmas are package-internal scaffolding for `Move`, `Link` and
`Unlink`.

Two of them deserve a word, because an empty body or an unsatisfiable
precondition is exactly what this file exists to flag:

- `VisitSpec` has no body. That is the closure-specification idiom, not an
  assumption: it is declared with `spec`, is never called, and only states the
  contract that `proof cl implements VisitSpec{...}` has to discharge.
- `linContra`'s precondition is unsatisfiable by design. It closes branches
  that cannot happen (see the periodicity notes below) and is the one member
  the vacuity sweep is expected to pass.

Several lemmas (`mulStep`, `mulSucc`, `divIdentity`, `idxEq`, `rotRead`,
`cutRead`, ...) have an empty body `{}`. That is not an assumption either: an
empty-bodied ghost method is verified like any other, its postcondition proved
from its precondition by the solver alone. They exist to move a fact to the
call site as a postcondition, because Silicon's `assert` checks a fact without
assuming it.

## The encoding: ownership keyed by the element set

`Mem(rs, vs)` owns the elements `rs` of one ring, in forward order, storing the
values `vs`. Ownership is keyed by the *set* of elements, one quantified
permission per field, as `container/list` does:

```gobra
(forall p *Ring :: {p.next}  p elem ElemSet(rs) ==> acc(&p.next)) &&
(forall p *Ring :: {p.prev}  p elem ElemSet(rs) ==> acc(&p.prev)) &&
(forall p *Ring :: {p.Value} p elem ElemSet(rs) ==> acc(&p.Value)) &&
```

Distinctness is the cardinality `len(ElemSet(rs)) == len(rs)`, which has no
quantifier at all; `LemmaDistinct` unpacks it into the pairwise form where a
proof needs it. Linkage is one quantifier per direction, triggered on the field
read (`{rs[i].next}`), so naming a neighbour does not re-trigger the body.

This encoding replaced an index-keyed one, `forall i :: acc(rs[i])`, and is
what made the same-ring case of `Link` provable at all. The measurements that
led to it, from the abandoned attempt on the old encoding:

- **The index-keyed footprint could merge but not split.** The different-ring
  case of `Link` merges two footprints, and verified; the same-ring case splits
  one, and a standalone reproduction of just the split failed after 4 m 54 s.
  Keyed by pointer instead, split, merge and three-way split verified in 17 s.
- **`acc(p)` on a struct with an interface-typed field breaks the cut.** The
  same splitting lemma verified in 24 s with `Value int` and failed after
  5 m 25 s with `Value any` under whole-struct `acc(rs[i])`; one `acc(&p.f)` per
  field with `Value any` verified in 19 s. `Ring.Value` is `any`, hence the
  per-field quantifiers.
- **`old(...)` in a splitting lemma's contract cannot be discharged by the
  caller.** The facts a split hands out are transported as pre- and
  postconditions on the pieces, never framed with `old`.

Keyed by the set, a split or merge of the footprint is set algebra
(`spliceSets`, `cutSets`), proved once in pure lemmas instead of inside every
fold.

## Link and Unlink

`Link` takes, as ghost arguments, the decomposition of `r`'s ring that its
results are phrased in: `rs == {r} ++ ts`. When `s` is on another ring, `ss` is
that ring; when `s` is on `r`'s own ring, `ss` is empty and `ts` splits as
`us ++ ks` — the elements `Link` unlinks, then the ones `r` keeps, which start
at `s` (or `s == r` when `ks` is empty):

```go
// @ ensures   ret == (len(ts) > 0 ? ts[0] : r) && ret != nil
// @ ensures   s == nil ==> Mem(rs, vs) && IsInit(rs, vs)
// @ ensures   s != nil && len(ss) > 0 ==> Mem(seq[*Ring]{r} ++ ss ++ ts, seq[any]{v0} ++ ws ++ tvs)
// @ ensures   s != nil && len(ss) == 0 ==> Mem(seq[*Ring]{r} ++ ks, seq[any]{v0} ++ kvs)
// @ ensures   s != nil && len(ss) == 0 && len(us) > 0 ==> Mem(us, uvs) && IsInit(us, uvs)
```

The four pointer writes run inside an `outline` block. An outline is verified
against its own contract in a clean context, so the surgery does not see the
state `Next` and `Prev` leave behind on the way there. Gobra encodes an outline
as a Viper method of its own, which matters when isolating it: `-i
ring.go@<line>` on `Link`'s signature verifies `Link` *without* its outline,
and the outline has to be targeted by a line inside it.

For the same-ring case, the cut itself happens before the writes, in a lemma:
`cutSplit` consumes `Mem(rs, vs)` and returns the footprint already divided into
the two rings `Link` leaves behind, `crs = r ++ ks` and `us`, each with its own
values, membership and links. It states only the links the four writes leave
alone, plus the few distinctness facts the folds need to know a write did not
touch a link they read. After the writes, each ring folds from its own facts,
with no index mapping back into `rs`. `cutFacts` is the lemma's heap-free half;
it keeps `LemmaDistinct`'s pairwise quantifier over `rs` out of `cutSplit`'s
context. See "Performance" for why the proof is shaped this way.

`Unlink(n)` is `Link` with `s = r.Move(n+1)`. Its contract counts in
`u = Wrap(n, len(rs))`, the `n % r.Len()` of its doc comment: `rs[1:1+u]` is
the removed subring and `r` keeps the rest. `wrapSucc` relates the position
`Move(n+1)` reaches to `u`. The body gains only an intermediate local for
`Move`'s result.

`Unlink` asks for `rs[0] == r` and `Link` for `rs == {r} ++ ts`. A client
holding another element re-roots first with `LemmaRotate`.

## Re-rooting: LemmaRotate

```gobra
requires  0 <= i && i < len(rs)
requires  Mem(rs, vs) && IsInit(rs, vs)
ensures   Mem(rs[i:] ++ rs[:i], vs[i:] ++ vs[:i])
ensures   IsInit(rs[i:] ++ rs[:i], vs[i:] ++ vs[:i])
func LemmaRotate(rs seq[*Ring], vs seq[any], i int)
```

lists the same ring from `rs[i]`. Under the set-keyed encoding a rotation
leaves the element set unchanged (`rotSets`), so the footprint is not split at
all and the lemma is cheap. It closes the gap the previous version of this
file recorded: `Do`, `Link` and `Unlink` still ask for the handle to be first,
but a client can now always make it so. `TestLink1`, `TestUnlink` and
`TestLink3` use it.

## Tests

`ring_test.gobra` reproduces every test of `ring_test.go` — `TestCornerCases`,
`TestNew`, `TestLink1`, `TestLink2`, `TestLink3`, `TestUnlink`,
`TestLinkUnlink`, `TestMoveEmptyRing` — together with the helpers `verify`,
`makeN` and `sumN`, with every `t.Errorf` turned into an `assert` proved
unreachable. Only `dump` is not translated: it is a debugging aid that
exercises `fmt`, not the ring. One test is added, `testMoveIsNotDegenerate`,
which pins down the element `Move` returns.

## Periodicity of `%` on Z3 4.14 and later

`wrapShift` used to have an empty body, its postcondition
`Wrap(k+m, m) == Wrap(k, m)` left to Z3's axioms for `%`. That stopped working
on Z3 4.14 and later — the version the CI image ships, 4.16.0, reports it as
failing — because the solver can no longer relate `(k+m) % m` to `k % m` for a
symbolic `m`. It now has a real proof, via uniqueness of the quotient-remainder
decomposition (`divUnique`), and the arithmetic is shaped by three things
measured on Z3 4.16:

- **Only non-negative dividends.** Z3 still proves the division identity and
  the small-value facts for `%` on non-negative dividends, and proves neither
  on negative ones. `Wrap` is therefore written
  `k >= 0 ? k % m : (m-1) - ((-k-1) % m)`, the same function as the previous
  `((k % m) + m) % m` but with `%` applied only where the solver can follow it.
- **Non-linear steps are lemmas, not asserts.** `mulStep` and `mulSucc` carry
  the two product facts uniqueness needs, and their callers get them as
  postconditions.
- **Products are kept out of the final contradiction.** Even with those facts in
  hand, the contradiction in `divUnique` — linear in the atoms `q1*m` and
  `q2*m` — is not found while those terms are in the query. `linContra` takes
  them as plain parameters, so the solver sees only a linear problem.

`modPred`/`wrapNeg` (for the test's backward moves) and `modSucc`/`wrapSucc`
(for `Unlink`) are built the same way.

## Assumptions

**None.** There is no `assume` and no `trusted` in the package or its tests.
Every member with a body and every test function was rechecked for vacuity by
placing `assert false` first in its body and confirming that Gobra reports an
error; the only expected exception is `linContra`, whose precondition is false
on purpose. The same was done for both branches inside `Link`'s outline (the
different-ring case and the cut), targeting the outline itself: both are
reachable.

## Performance

The package and its tests verify in about 27 s on 4 local cores with Z3 4.16.0
(four consecutive runs: 25 to 28 s), with `assert_timeout` at 5 s. No member
takes more than 5 s; `Link` is the slowest at about 4.5 s.

That is the result of restructuring `Link`'s same-ring case for Gobra master,
where the earlier proof no longer went through. The earlier version did the cut
inside the outline: one unfolded `Mem(rs, vs)`, the index mappings between `rs`
and its parts, the set algebra of the cut and `LemmaDistinct`'s pairwise
quantifier were all live at the four field writes and at the folds after them.
On the Gobra of October that took about 6 minutes, almost all of it in that
branch. On Gobra master it failed at the third write, and run alone it made Z3
diverge (5.4 GB, no result after 25 minutes even with a 60 s query budget).
Two intermediate attempts confirmed that the cost was the context, not one
missing fact: keeping only the mappings out of the writes' context moved the
failure to a fold, and keeping only the set algebra out of it diverged.

What fixed it is moving the cut out of the outline into lemmas with explicit
contracts (`cutSplit`, `cutFacts`), each verified once in its own small
context, and stating each fact in the direction its consumer needs it:
`keptRead` and `keptReadV` map the kept ring back into `rs` triggered on the
kept ring itself (the existing `cutRead` maps only from `ks`), and `notKept`
states pointwise that no unlinked element is kept, instead of leaving it to set
reasoning at every read. Measured on Gobra master:

| What | Before | After |
| --- | --- | --- |
| Whole package | 1 error, about 2 min | 0 errors, 25 to 28 s |
| `Link`'s outline, run alone | diverges | 17 s |
| `cutSplit`, run alone | (did not exist) | 15 s |
| `cutFacts`, run alone | (did not exist) | 18 s |

## Proof stability in New

A style review reported that `New`'s loop invariant fails intermittently with
"Quantified resource rs[k] might not be injective", 2 runs in 6. That was not
reproducible here, and the most likely explanation is machine load: with
`assert_timeout: 5000`, a query close to the budget is reported as a failure
rather than as a timeout. The invariant was hardened anyway: Silicon consumes
loop-invariant conjuncts left to right, so distinctness — which the injectivity
check needs — is listed before the quantified permission rather than after it.

## Gobra version

Moving to Gobra master (viperproject/gobra@eba3d1c) took two changes besides
the `Link` restructuring above:

- **`VisitSpec` is declared with `spec`.** Gobra master (#1115) requires a
  closure specification to be declared with `spec` rather than `func`.
- **`VisitSpec` is no longer `ghost`.** Gobra master rejects a ghost closure
  spec implemented by a closure that is neither ghost nor pure. The function
  `Do` is given is the client's real code, the summing closure of the tests
  for one, so the spec was never ghost; only its `vis` and `prev` parameters
  are.

**Known Gobra bug: the command-line tool hangs on this package.** On Gobra
master, any `spec` declaration makes the command-line tool hang after a stack
overflow in `StatsCollector.getMemberInformation`. It has no case for the
closure-spec declaration node, which is its own code root, so its fallback case
recurses on the same node forever. Gobra's own regression test
`regressions/issues/000878.gobra` hangs the same way from the command line;
Gobra's CI does not exercise that code. The results in this file were obtained
with a local Gobra build that adds the missing case:

```scala
case p: PClosureSpecDecl =>
  GobraMemberInfo(pkgId, pkgName, p.id.name, formatArgs(p.args), FunctionDeclaration,
    hasSpecification = hasFormalSpec(p.spec),
    isTrusted = p.spec.isTrusted,
    isAbstractAndNotImported = false,
    isImported,
    isBuiltIn)
```

CI works around it the same way. For this package only, the workflow builds a
Gobra image from Gobra master with the same Dockerfile Gobra's own CI uses for
the published image, applies `.github/gobra/closure-spec-stats.patch` (exactly
the case above) while master still lacks the fix, and runs gobra-action on that
image. Once master has the fix, the check finds it and applies nothing, and the
image is Gobra master as published.

## Scope

- Termination is in scope: every member and every loop carries a `decreases`.
- Overflow checking is **not** enabled (`--overflow` is not set in
  `src/gobra-mod.json`), so Gobra models Go's `int` as a mathematical integer.
  Nothing here is proved about `int` wraparound — in particular `Unlink`'s
  `n + 1` for `n` the largest `int`.
