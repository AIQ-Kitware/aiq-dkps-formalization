# Journal presentation challenges

The three formalization listings in `papers/dk_formalization_journal` exhibit four theorems. A fifth target checks the implication from the counterexample to the refutation. `Conformance.lean` assembles the five challenge statements. The solution imports the production proofs and the statement vocabulary.

| Listing | Mathematical content | Shared definitions |
|---|---|---|
| 1 | Real/complex, separable, possibly unbounded sine-theta estimate, including all three separation alternatives and both norm-membership conditions | `SineTheta/PresentationVocabulary.lean`, `Sylvester/Gap.lean`, `OperatorIdeal/NormalizedUnitaryInvariantNorm.lean` |
| 2 | Every acute positive angle occurs for two real planes in four dimensions, with an orthogonal transporter attaining the stated trace minimum and beating their canonical direct rotation | `DirectRotation/CounterexampleVocabulary.lean`, `DirectRotation/Basic.lean`, native Ky Fan sum |
| 3 | Attained least trace and Schatten power costs equal the corresponding finite matching minima | [Matching vocabulary](MatchingVocabulary.lean), [trace-norm challenge](MatchingConformance.lean#L17), [Schatten challenge](MatchingConformance.lean#L24) |

The counterexample's subspaces and transporter are existentially quantified. The challenge does not mention the concrete coordinate planes or matrices used by the proof. The norm is the sum of the four singular values of the full displacement. The `IsLeast` conclusions in Formalization 3 include membership (attainment) and a lower bound on every feasible cost. In the matching vocabulary, the transport fiber is represented by unitary conjugacy of orthogonal projections; the proof module relates this to mapping the subspaces. The exponent is a real number, not an extended nonnegative real.

The matching challenge builds using only Mathlib and Tau Ceti. It defines the
Schatten pair weight as a scalar minimum over a closed phase interval. The
solution uses the existing equality with the optimal-phase formula for
`1 < p < 2` and the closed trace-norm formula at `p = 1`.

Run from the repository root:

```sh
lake build Challenge.Journal.Conformance Challenge.Journal.Leaderboard
python3 scripts/check_comparator_signatures.py --no-build comparator/challenge-journal.json
bash scripts/run_challenge_comparator.sh --config comparator/challenge-journal.json
```

Comparator tests the exported declarations and permitted axiom dependencies. It does not by itself establish semantic agreement with the conventional mathematical statements; the definitions, hypothesis predicates, and norm scope remain part of the reader-facing specification. In particular the independent review of the source sine-theta norm/domain/angle alignment in `docs/semantic-alignment/davis-kahan-sin-theta-sme-review.md` remains relevant.

Verified on 4 December 2026: both modules compile, all five signature comparisons pass, and actual Comparator execution passes all five targets (exit 0). This remains an explicit opt-in configuration. On this VM Go/landrun is unavailable; the documented `--fake-landrun` option was used, which omits the exporter sandbox but performs the same comparison and Lean kernel checks. The axiom allowlist and `enable_nanoda: false` setting are unchanged.

The fifth target is
`SmallAngleCounterexample.directRotation_traceNorm_counterexample_implies_not_proposition4_4`.
`DirectRotationTraceNormCounterexample` transparently quantifies the full statement
of Listing 2, including dimensions, both angles, both costs, strict improvement,
and global optimality. `directRotation_traceNorm_counterexample_spec` checks that
the displayed theorem supplies exactly that proposition. `journal_not_proposition4_4`
applies the implication to it.

The implication lives in `CounterexampleImplication.lean`. Its imports are only
`CounterexampleVocabulary` and `Proposition44Vocabulary` (and their general
infrastructure). The latter contains the unchanged transcription formerly in
`ShortRotationCounterexample.lean`. Neither the fixed-angle refutation nor the
coordinate construction is available to the implication proof. At angle π/6,
the hypothesis supplies a strict trace improvement, while Proposition 4.4,
specialized to `UnitarilyInvariantSeminorm.kyFan 4`, asserts the reverse inequality.
The other conclusions of the hypothesis retain the informative manuscript
specification even though only its strict improvement is needed for this bridge.
