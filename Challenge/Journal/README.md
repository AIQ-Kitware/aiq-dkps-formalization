# Journal presentation challenges

The journal Comparator checks five targets for the three formalization
listings. `Conformance.lean` assembles the statements from Mathlib, Tau Ceti,
and the definitions linked below. `Leaderboard.lean` connects them to the
production proofs.

| Listing | Challenge statements |
|---|---|
| 1 | [Sine-theta estimate](../DavisKahanSource/HeadlineSine/Conformance.lean#L25) |
| 2 | [Trace-norm counterexample](Conformance.lean#L16), [implication refuting Proposition 4.4](Conformance.lean#L20) |
| 3 | [Trace-norm matching](MatchingConformance.lean#L17), [Schatten matching](MatchingConformance.lean#L24) |

The sine estimate uses the modulus of the complementary-projection block.
Its solution identifies that modulus with the functional-calculus sine on
trial coordinates and applies the exhibited `sinTheta_unbounded_estimate`.
[Sine vocabulary](../DavisKahanSource/HeadlineSine/Vocabulary.lean)

The counterexample specifies both principal angles, both trace costs, strict
improvement, and global optimality. Its implication specializes the example
to `π/6` and the proposition to the Ky Fan 4 trace norm. The implication
module sees the definitions and upstream infrastructure. The solution also
applies it to the exhibited theorem.
[Counterexample and proposition](../DavisKahanSource/Refutation/Vocabulary.lean) ·
[Implication proof](CounterexampleImplication.lean)

The matching statements use `IsLeast` to assert attainment and a lower bound
on every orthogonal transport cost. The Schatten pair weight is a scalar
minimum over a closed phase interval. Its solution uses the existing
equalities with the optimal-phase formula for `1 < p < 2` and the closed
trace-norm formula at `p = 1`. [Matching vocabulary](MatchingVocabulary.lean)

Run from the repository root.

```sh
lake build Challenge.Journal.Conformance Challenge.Journal.Leaderboard
python3 scripts/check_comparator_signatures.py --no-build comparator/challenge-journal.json
bash scripts/run_challenge_comparator.sh --config comparator/challenge-journal.json
```

The VM runs use `--fake-landrun` for the exporter and retain Lean kernel replay.
[Verification record](../../papers/dk_formalization_journal/research/claims_to_evidence.md#journal-presentation-verification-4-december-2026)
