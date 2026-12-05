# Davis–Kahan 1970 source results

The source suites cover all 29 results in the manuscript's appendix and the
[reviewed result inventory](../../dev/davis-kahan-1970-formalization-result-inventory.json).
The result IDs in the challenge statements match the manuscript and the
inventory. Each link opens a theorem in a Conformance module. The PDF opens
one representative signature per ID. The index below lists every challenged
clause and scalar branch.

| Manuscript result ID | Challenge statements |
| --- | --- |
| <a name="s2-sin-theta"></a>`S2-sin-theta` | [Sine estimate](HeadlineSine/Conformance.lean#L25) |
| <a name="s2-tan-theta"></a>`S2-tan-theta` | [Ambient (complex)](HeadlineTangent/Conformance.lean#L29), [Ambient (real)](HeadlineTangent/Conformance.lean#L58), [Directed (complex)](HeadlineTangent/Conformance.lean#L78), [Directed (real)](HeadlineTangent/Conformance.lean#L97) |
| <a name="s2-sin-two-theta"></a>`S2-sin-two-theta` | [Directed and ambient double-angle sine estimates](NormEstimates/DoubleAngleConformance.lean#L26) |
| <a name="s2-tan-two-theta"></a>`S2-tan-two-theta` | [Ambient (complex)](HeadlineTangent/Conformance.lean#L131), [Ambient (real)](HeadlineTangent/Conformance.lean#L153), [Directed (complex)](HeadlineTangent/Conformance.lean#L175), [Directed (real)](HeadlineTangent/Conformance.lean#L197) |
| <a name="dk-3.1-prop"></a>`DK-3.1-prop` | [Existence, uniqueness, and positive diagonal blocks](Geometry/RotationConformance.lean#L21) |
| <a name="dk-3.2-prop"></a>`DK-3.2-prop` | [Existence criterion](Geometry/RotationConformance.lean#L35), [Nonuniqueness](Geometry/RotationConformance.lean#L42) |
| <a name="dk-3.3-prop"></a>`DK-3.3-prop` | [Forward (complex)](Geometry/RotationConformance.lean#L55), [Converse (complex)](Geometry/RotationConformance.lean#L67), [Forward (real)](Geometry/RotationConformance.lean#L89), [Converse (real)](Geometry/RotationConformance.lean#L101) |
| <a name="dk-3.4-prop"></a>`DK-3.4-prop` | [Complex](Geometry/RotationConformance.lean#L121), [Real](Geometry/RotationConformance.lean#L153) |
| <a name="dk-3.1-thm"></a>`DK-3.1-thm` | [Classification (complex)](Geometry/ClassificationConformance.lean#L64), [Classification (real)](Geometry/ClassificationConformance.lean#L90), [Realization (complex)](Geometry/RealizationConformance.lean#L24), [Realization (real)](Geometry/RealizationConformance.lean#L38) |
| <a name="dk-3.1-cor"></a>`DK-3.1-cor` | [Compact classification](Geometry/ClassificationConformance.lean#L26), [Realization with angle-zero multiplicities](Geometry/RealizationConformance.lean#L52) |
| <a name="dk-3.5-prop"></a>`DK-3.5-prop` | [Commutations](Geometry/AngleConformance.lean#L23), [Eigenvector rotation angle](Geometry/AngleConformance.lean#L32), [Maximal angle eigenspace](Geometry/AngleConformance.lean#L41) |
| <a name="dk-3.2-cor"></a>`DK-3.2-cor` | [Reversal symmetry](Geometry/AngleConformance.lean#L53) |
| <a name="dk-4.1-prop"></a>`DK-4.1-prop` | [Complex](NormEstimates/RotationSylvesterConformance.lean#L23), [Real](NormEstimates/RotationSylvesterConformance.lean#L94) |
| <a name="dk-4.1-cor"></a>`DK-4.1-cor` | [Complex](NormEstimates/RotationSylvesterConformance.lean#L45), [Real](NormEstimates/RotationSylvesterConformance.lean#L115) |
| <a name="dk-4.2-prop"></a>`DK-4.2-prop` | [Complex](Geometry/AngleConformance.lean#L73), [Real](Geometry/AngleConformance.lean#L89) |
| <a name="dk-4.3-prop"></a>`DK-4.3-prop` | [Complex](NormEstimates/RotationSylvesterConformance.lean#L59), [Real](NormEstimates/RotationSylvesterConformance.lean#L129) |
| <a name="dk-4.4-prop"></a>`DK-4.4-prop` | [Refutation of the printed claim](Refutation/Conformance.lean#L14) |
| <a name="dk-5.1-thm"></a>`DK-5.1-thm` | [Banach-space Sylvester estimate](NormEstimates/RotationSylvesterConformance.lean#L165) |
| <a name="dk-5.2-thm"></a>`DK-5.2-thm` | [Complex](NormEstimates/RotationSylvesterConformance.lean#L72), [Real](NormEstimates/RotationSylvesterConformance.lean#L142) |
| <a name="dk-5.1-lem"></a>`DK-5.1-lem` | [Complex](StrongCutoffs/Conformance.lean#L30), [Real](StrongCutoffs/Conformance.lean#L45) |
| <a name="dk-6.1-lem"></a>`DK-6.1-lem` | [Forward (complex)](NormEstimates/Section6Conformance.lean#L102), [Forward (real)](NormEstimates/Section6Conformance.lean#L142), [Converse (complex)](NormEstimates/Section6Conformance.lean#L123), [Converse (real)](NormEstimates/Section6Conformance.lean#L163) |
| <a name="dk-6.2-lem"></a>`DK-6.2-lem` | [Reflection pinch](NormEstimates/Section6Conformance.lean#L68) |
| <a name="dk-6.1-prop"></a>`DK-6.1-prop` | [Symmetric sine estimate](NormEstimates/Section6Conformance.lean#L79) |
| <a name="dk-6.1-thm"></a>`DK-6.1-thm` | [Complex](NormEstimates/Section6Conformance.lean#L18), [Real](NormEstimates/Section6Conformance.lean#L43) |
| <a name="dk-6.2-thm"></a>`DK-6.2-thm` | [Complex](NormEstimates/Section6Conformance.lean#L182), [Real](NormEstimates/Section6Conformance.lean#L205) |
| <a name="dk-6.3-thm"></a>`DK-6.3-thm` | [Directed tangent (complex)](HeadlineTangent/Conformance.lean#L78), [Directed tangent (real)](HeadlineTangent/Conformance.lean#L97) |
| <a name="dk-6.3-lem"></a>`DK-6.3-lem` | [Complex](NormEstimates/Section6Conformance.lean#L230), [Real](NormEstimates/Section6Conformance.lean#L248) |
| <a name="dk-8.1-thm"></a>`DK-8.1-thm` | [Branch existence and compression (complex)](BranchSelection/UnboundedConformance.lean#L98), [Branch existence and compression (real)](BranchSelection/UnboundedConformance.lean#L215), [Spectral placement iff (complex)](BranchSelection/UnboundedConformance.lean#L27), [Spectral placement iff (real)](BranchSelection/UnboundedConformance.lean#L144), [Lower compression (complex)](BranchSelection/UnboundedConformance.lean#L60), [Lower compression (real)](BranchSelection/UnboundedConformance.lean#L177), [Upper eigenvalues (complex)](BranchSelection/FiniteConformance.lean#L25), [Lower eigenvalues (complex)](BranchSelection/FiniteConformance.lean#L43), [Upper eigenvalues (real)](BranchSelection/FiniteConformance.lean#L107), [Lower eigenvalues (real)](BranchSelection/FiniteConformance.lean#L125), [Upper gauge bound (complex)](BranchSelection/FiniteConformance.lean#L61), [Lower gauge bound (complex)](BranchSelection/FiniteConformance.lean#L80), [Upper gauge bound (real)](BranchSelection/FiniteConformance.lean#L143), [Lower gauge bound (real)](BranchSelection/FiniteConformance.lean#L163) |
| <a name="dk-8.2-thm"></a>`DK-8.2-thm` | [Acute branch from residual smallness (complex)](BranchSelection/UnboundedConformance.lean#L378), [Acute branch from residual smallness (real)](BranchSelection/UnboundedConformance.lean#L405), [Perturbation bound (complex)](BranchSelection/UnboundedConformance.lean#L254), [Residual bound (complex)](BranchSelection/UnboundedConformance.lean#L285), [Perturbation bound (real)](BranchSelection/UnboundedConformance.lean#L316), [Residual bound (real)](BranchSelection/UnboundedConformance.lean#L347) |

There are 75 distinct challenged declarations. The two directed tangent
declarations serve both the Section 2 single-angle tangent result and
Theorem 6.3. The Proposition 4.4 target refutes the printed proposition in
Mathlib and Tau Ceti vocabulary. The journal suite uses the same vocabulary
to check the parameterized counterexample and its implication for the
proposition.

Conformance modules contain the mathematical signatures and deliberate proof
holes. Their import trees contain only Mathlib, Tau Ceti, and challenge-owned
mathematical definitions. Leaderboard modules import the production proofs
and connect them to those definitions. The inventory's reviewed source boundaries
determine which clauses must appear here. Comparator checks agreement with the
challenge types and the permitted proof dependencies.

The four Section 2 headline results use Mathlib and Tau Ceti vocabulary for
the normalized ideal, gap conditions, and ambient and directed angles.
The ambient double-angle tangent uses an ordered reducing splitting,
which includes spectral subspaces with the stated form gap.
[Ideal and gap vocabulary](HeadlineSine/Vocabulary.lean) ·
[Angle vocabulary](AngleVocabulary.lean) ·
[Ritz data and tangents](HeadlineTangent/Vocabulary.lean)

Propositions 3.1–3.4 use Mathlib and Tau Ceti vocabulary for direct rotations,
crossed intersections, principal square roots, and reflections. The solution
relates positivity of the real square root's Hermitian part to the right
half-plane condition after complexification.
[Rotation vocabulary](Geometry/RotationVocabulary.lean) ·
[Challenges](Geometry/RotationConformance.lean)

Theorem 3.1 and Corollary 3.1 share a spectral multiplicity model given by
a measure class, measurable multiplicity level sets, and coordinate
multiplication on `L²`. The realization clauses give the projection matrix
and account for the two zero-angle spaces.
[Classification statements](Geometry/ClassificationConformance.lean) ·
[Realization statements](Geometry/RealizationConformance.lean)

The Section 6 estimates reuse the normalized ideal, exact spectral
decomposition, and separation from the headline sine challenge. The trial
map uses the lower frame bound and its polar factor, and the arbitrary
sine representative is specified by its singular values.
[Section 6 statements](NormEstimates/Section6Conformance.lean)

Theorems 8.1 and 8.2 express branch selection by reduction, ordered forms,
and the maximal angle. The finite clauses use the singular values of the
positive shifted blocks at their block indices, which are the ordered
eigenvalues in the source estimates.
[Unbounded statements](BranchSelection/UnboundedConformance.lean) ·
[Finite statements](BranchSelection/FiniteConformance.lean)

Run from the repository root with the usual Comparator installation:

```sh
python3 scripts/check_comparator_signatures.py comparator/davis-kahan-source-*.json
configs=()
for config in comparator/davis-kahan-source-*.json; do
    configs+=(--config "$config")
done
bash scripts/run_challenge_comparator.sh "${configs[@]}"
```

The configurations are explicit opt-ins alongside the historical exhibition
and the journal presentation suite. There are no expected missing targets.
On hosts without landrun, the runner accepts `--fake-landrun` and still runs
the exported comparison and Lean kernel replay. The classification and realization configurations have large proof exports.
They share the geometry modules and run separately to bound the memory needed
for an individual comparison.

All 75 standalone signatures passed preflight. Comparator completed Lean
kernel replay for 73 targets, covering 28 of the 29 results in full and the
realization clauses of Theorem 3.1. Nanoda accepted both remaining proofs,
the real and complex spectral-multiplicity classification clauses of
Theorem 3.1. Comparator's default Lean kernel replay is pending for both.
[Verification evidence](../../papers/dk_formalization_journal/research/claims_to_evidence.md#verification-checkpoint)
