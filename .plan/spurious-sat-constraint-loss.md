---
status: open
type: feature
priority: high
area: apalache-fix
---

# Spurious state-invariant verdicts with satisfying counterexamples (constraint-loss)

A consecution check (`--max-steps 2`, single `invariantFilter`
`1->state(N)`) reports `State 1: state invariant N violated` while the
reported counterexample trace SATISFIES the checked conjunct on both
states. Reproduced on stock 0.62.4 (`7954daf`) and this branch
(`baf5e414c`), on both SMT encodings (`oopsla19` default and `arrays`).
Holds on neighboring VCs in the same runs are genuine UNSAT
completions, so the failure mode is one-sided: false SAT with
satisfying models. Found by the picasu proof campaign
(`quint/inductive-proof-round2`); this entry is the fork-side record.
Foreign upstreams stay read-only.

## Reproduction (stock lane; narrow 15-variable pipeline model, PATHS p1..p3)

Each run: `--init initCompletion --step stepCompletion --max-steps 2`,
`--invariant Round2 --inductive-invariant Round2`, 40 GB heap, stock
0.62.4 server, fresh per rung. Only the filter differs:
`1->state(20)`, t200–299.

| rung | filter | result |
| --- | --- | --- |
| state(0) | `1->state(0)` | VIOLATES ~18 min — singleton mp-domain break (album row `itemSize = -1`); pre-state satisfies all 25 conjuncts |
| state(19) | `1->state(19)` | VIOLATES ~29 min — id-5 allocator shape (violates domains + IdBudget); checked conjunct holds in both states |
| state(20) | `1->state(20)` | VIOLATES ~22 min — id-5 shape; **the checked conjunct (`DupeCompleteRowAll`) holds in both states** |

Reproduction bundle (this repo has no lane artifacts; they live on
`codesam88/picasu@quint/upstream-repro`, `vc3-fix-validation/` @
`4e23f1a6`): three preserved `.itf.json` traces (rung-named at verdict
time), decoded per-conjunct tables (second-implementation decoder,
iterates actual map keys), exact rung configs, mapping probes.

## Why this is not the mapping, the lane, or the encoding

- **Not the mapping.** Inlined `q_inv` preserves source order end to
  end (stock CLI `04_OutInlinePass.tla`); 8/8 live fixture probes in
  both declaration orders select the declared conjunct per index;
  state(0) and state(19) above violate with witnesses breaking exactly
  their mapped conjuncts — while state(20) does not.
- **Not lane-specific.** Stock and fix builds agree on every rung
  (identical verdicts where the model is feasible; identical
  resource-death signatures where it is not).
- **Not encoding-specific.** The state(20) id-5 rung violates with the
  same satisfying post under `oopsla19` (~22 min) and `arrays`
  (~23 min).
- **Not a timeout artifact.** Genuine `violated` lines, completed
  runs, no `=> TIMEOUT` strings; neighbor holds on the same setup are
  genuine UNSAT completions (a 52-transition hold sweep completed on
  fresh iron).

## Suspected area

Constraint loss between the Keramelizer/rewriter and the checked
assertion, or a stale pre-state encoding interacting with the filter —
the witness is real (it genuinely breaks sibling conjuncts), only the
attribution is phantom. No fix proposed here; this is a
reproducer-backed record for whoever owns the sharing/memoization
work (the state-20 class is the powerset-prestate shape this branch
targets).
