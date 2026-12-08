# ApaFoldSet membership defect (#2) — investigation & fix plan

Branch: `fix/apafoldset-membership` (based on `origin/main` 78b8e72c9).
Reproducer: `test/tla/FoldSetOverFoldSet.tla` (commit 7ec642166).
Defect: `ApaFoldSet(op, base, S)` mis-evaluates when `S` is itself
fold-built; the identical fold over a concrete range is correct.

## Environment

- JDK: `~/.quint/jre` (set `JAVA_HOME`, prepend `$JAVA_HOME/bin`).
- sbt: `/home/codesam/tools/sbt/bin/sbt`.
- Built package present: `target/universal/apalache-0.63.1-SNAPSHOT`.
- Long builds/runs: redirect to a log under `/tmp/opencode/logs/`, then
  inspect; keep the path + exit code.

## Phase 0 — baseline (clean)

0.1 Stash the uncommitted debug prints as a scratch commit
    (`wip-instrumentation`); keep a clean tree for the fix.
0.2 Build the fork (`sbt apalacheCurrentPackage`, or incremental
    `sbt compile` + use `target/universal/apalache-0.63.1-SNAPSHOT`).
0.3 Run the reproducer predicates via the built CLI:
    `ISR6`, `ISZeq` (expected violate), `ISR6c`, `ISZceq`, `IT0`, `IT7`
    (expected hold). Record verdicts + runtimes.

## Phase 1 — pinpoint

1.1 Rebuild with the instrumentation; capture `getHas`/`nonDups` for the
    fold-built `ITEMSIZE_VALUES` and the literal `0..6`.
1.2 H2 (order): add a commutative-op variant (set union) and test
    whether `ISZ = ISZc` then.
1.3 H3 (cell): dump the inner fold result cell type + `hasPtr`.
1.4 H4 (dedup): dump `nonDups` for both sets.
1.5 Root-cause statement + minimal discriminating spec.

## Phase 2 — fix (chosen by Phase 1)

- (a) Concretize a non-literal set argument before folding.
- (b) Stabilise the fold-built cell (exact `has`, deterministic order).
- (c) Order-independent contract / reject non-commutative folds over
     symbolic sets.
Guard the hot path; no regression in the FoldSet unit tests.

## Phase 3 — confirm

3.1 Reproducer predicates hold; controls hold.
3.2 Wire the reproducer into `TestSymbStateRewriterFoldSet` (and/or an
    `.md` integration file).
3.3 Campaign reproducers: `spec/fold-narrow-inductive-proof.qnt`
    (spurious mp-domain violation should disappear / agree with map);
    `spec/map-prewiden-inductive-proof.qnt` (genuine counterexample).
3.4 `sbt test`.

## Phase 4 — stage upstream

Remove debug prints; commit fix + reproducer + regression test; push to
our fork; prepare the upstream report via the picasu bundle.

## Hypotheses

- H1 missing/extra members in the fold-built set's `has`.
- H2 iteration-order sensitivity (op ignores accumulator).
- H3 overapproximated fold result cell.
- H4 dedup predicate interaction.

## Outcome (2026-12-08): no Apalache soundness bug demonstrated

Systematic isolation (worker-hy4/beam/deepseek) results:

- Membership over fold-built record sets is SOUND. Exhaustive ladder
  (shallow fold -> 3-level nest -> campaign-sized 4860 shapes; plus
  fold-free controls, negative controls) found no case where a satisfying
  state is reported violated. The bloated symbolic `has` (up to 64
  SmtExprElemPtr members for a 7-element set) is present but does not
  break membership.
- The campaign's spurious verdicts trace to the FOLD VALUE, and to spec
  artifacts, not to membership:
  - fold-narrow reproducer's album fold drops the accumulator
    (`Set(true,false).fold(accS,(accB,hs) => ...)`), so the built domain
    has one itemSize; `PADOM != PADOMC`.
  - the pinned pre-widening entry (88747197^) accumulates correctly, but
    its violation is genuine (album itemCount = -1, predates the F2 clamp).
  - the corrected F4-widened/identity-fixed/accumulating scratch gives a
    GENUINE violation: album itemSize = 7 outside 0..6 (a true 4-member
    aggregate; the B5 widening to 0..2*(PATHS+1) fixes exactly this).
- FoldSetOverFoldSet.tla: L19 ignores its accumulator, so it is a
  non-commutative fold. docs/src/apalache/principles/folds.md:43-57,72-73
  state the order is arbitrary and the result is unique only for
  associative+commutative operators. The divergence it shows is
  documented behaviour, not a defect.

Conclusion: the #2 premise ("spurious violations with satisfying
counterexamples") is not reproduced by any spec whose fold semantics are
as documented. The original 12-05 scratch is not recoverable, so that
verdict cannot be re-adjudicated; every re-derivable case is explained.

Open (non-soundness) follow-up: the fold-built set's `has` is bloated
(padded/interleaved candidates from CherryPick.pickSet), which makes
folds iterate far more candidates than the set has elements. That is a
performance/canonicalisation issue, not a correctness one.
