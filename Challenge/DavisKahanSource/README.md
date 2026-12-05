# Davis–Kahan 1970 source results

The source suites cover all 29 results in the manuscript's appendix and the
[reviewed result inventory](../../dev/davis-kahan-1970-formalization-result-inventory.json).
The result IDs in the challenge statements match the manuscript and the
inventory. Each link opens a theorem declaration in `Conformance.lean`.
A result can require several declarations to cover its conclusions or its real
and complex branches.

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
| <a name="dk-3.1-thm"></a>`DK-3.1-thm` | [Classification (complex)](Geometry/Conformance.lean#L290), [Classification (real)](Geometry/Conformance.lean#L316), [Realization (complex)](Geometry/Conformance.lean#L206), [Realization (real)](Geometry/Conformance.lean#L223) |
| <a name="dk-3.1-cor"></a>`DK-3.1-cor` | [Compact classification](Geometry/Conformance.lean#L49), [Realization with angle-zero multiplicities](Geometry/Conformance.lean#L97) |
| <a name="dk-3.5-prop"></a>`DK-3.5-prop` | [Commutations](Geometry/AngleConformance.lean#L22), [Eigenvector rotation angle](Geometry/AngleConformance.lean#L31), [Maximal angle eigenspace](Geometry/AngleConformance.lean#L40) |
| <a name="dk-3.2-cor"></a>`DK-3.2-cor` | [Reversal symmetry](Geometry/AngleConformance.lean#L52) |
| <a name="dk-4.1-prop"></a>`DK-4.1-prop` | [Complex](NormEstimates/RotationSylvesterConformance.lean#L23), [Real](NormEstimates/RotationSylvesterConformance.lean#L94) |
| <a name="dk-4.1-cor"></a>`DK-4.1-cor` | [Complex](NormEstimates/RotationSylvesterConformance.lean#L45), [Real](NormEstimates/RotationSylvesterConformance.lean#L115) |
| <a name="dk-4.2-prop"></a>`DK-4.2-prop` | [Complex](Geometry/AngleConformance.lean#L72), [Real](Geometry/AngleConformance.lean#L88) |
| <a name="dk-4.3-prop"></a>`DK-4.3-prop` | [Complex](NormEstimates/RotationSylvesterConformance.lean#L59), [Real](NormEstimates/RotationSylvesterConformance.lean#L129) |
| <a name="dk-4.4-prop"></a>`DK-4.4-prop` | [Refutation of the printed claim](Refutation/Conformance.lean#L14) |
| <a name="dk-5.1-thm"></a>`DK-5.1-thm` | [Banach-space Sylvester estimate](NormEstimates/RotationSylvesterConformance.lean#L165) |
| <a name="dk-5.2-thm"></a>`DK-5.2-thm` | [Complex](NormEstimates/RotationSylvesterConformance.lean#L72), [Real](NormEstimates/RotationSylvesterConformance.lean#L142) |
| <a name="dk-5.1-lem"></a>`DK-5.1-lem` | [Complex](StrongCutoffs/Conformance.lean#L29), [Real](StrongCutoffs/Conformance.lean#L44) |
| <a name="dk-6.1-lem"></a>`DK-6.1-lem` | [Forward (complex)](NormEstimates/Conformance.lean#L131), [Forward (real)](NormEstimates/Conformance.lean#L171), [Converse (complex)](NormEstimates/Conformance.lean#L152), [Converse (real)](NormEstimates/Conformance.lean#L192) |
| <a name="dk-6.2-lem"></a>`DK-6.2-lem` | [Reflection pinch](NormEstimates/Conformance.lean#L91) |
| <a name="dk-6.1-prop"></a>`DK-6.1-prop` | [Symmetric sine estimate](NormEstimates/Conformance.lean#L106) |
| <a name="dk-6.1-thm"></a>`DK-6.1-thm` | [Complex](NormEstimates/Conformance.lean#L33), [Real](NormEstimates/Conformance.lean#L61) |
| <a name="dk-6.2-thm"></a>`DK-6.2-thm` | [Complex](NormEstimates/Conformance.lean#L237), [Real](NormEstimates/Conformance.lean#L259) |
| <a name="dk-6.3-thm"></a>`DK-6.3-thm` | [Directed tangent (complex)](HeadlineTangent/Conformance.lean#L78), [Directed tangent (real)](HeadlineTangent/Conformance.lean#L97) |
| <a name="dk-6.3-lem"></a>`DK-6.3-lem` | [Complex](NormEstimates/Conformance.lean#L287), [Real](NormEstimates/Conformance.lean#L305) |
| <a name="dk-8.1-thm"></a>`DK-8.1-thm` | [Branch existence and compression (complex)](BranchSelection/Conformance.lean#L102), [Branch existence and compression (real)](BranchSelection/Conformance.lean#L202), [Spectral placement iff (complex)](BranchSelection/Conformance.lean#L49), [Spectral placement iff (real)](BranchSelection/Conformance.lean#L149), [Lower compression (complex)](BranchSelection/Conformance.lean#L73), [Lower compression (real)](BranchSelection/Conformance.lean#L173), [Upper eigenvalues (complex)](BranchSelection/Conformance.lean#L281), [Lower eigenvalues (complex)](BranchSelection/Conformance.lean#L298), [Upper eigenvalues (real)](BranchSelection/Conformance.lean#L361), [Lower eigenvalues (real)](BranchSelection/Conformance.lean#L380), [Upper gauge bound (complex)](BranchSelection/Conformance.lean#L315), [Lower gauge bound (complex)](BranchSelection/Conformance.lean#L334), [Upper gauge bound (real)](BranchSelection/Conformance.lean#L399), [Lower gauge bound (real)](BranchSelection/Conformance.lean#L421) |
| <a name="dk-8.2-thm"></a>`DK-8.2-thm` | [Acute branch from residual smallness (complex)](BranchSelection/Conformance.lean#L638), [Acute branch from residual smallness (real)](BranchSelection/Conformance.lean#L665), [Perturbation bound (complex)](BranchSelection/Conformance.lean#L473), [Residual bound (complex)](BranchSelection/Conformance.lean#L508), [Perturbation bound (real)](BranchSelection/Conformance.lean#L543), [Residual bound (real)](BranchSelection/Conformance.lean#L578) |

There are 75 distinct challenged declarations. The two directed tangent
declarations serve both the Section 2 single-angle tangent result and
Theorem 6.3. The Proposition 4.4 target refutes the printed proposition in
Mathlib and Tau Ceti vocabulary. The journal suite uses the same vocabulary
to check the parameterized counterexample and its implication for the
proposition.

Conformance modules contain the mathematical signatures and deliberate proof
holes. Each elaborates with the definitions and infrastructure its signatures
need, independently of the declarations it challenges. Leaderboard modules
import the production proofs. The inventory's reviewed source boundaries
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

The verification checkpoint passed signature preflight for all 75 targets and
actual Comparator for 73. The two spectral-multiplicity classification runs
were terminated by the environment with exit 143 before a verdict. See the
[journal evidence ledger](../../papers/dk_formalization_journal/research/claims_to_evidence.md#verification-checkpoint)
for the recorded checks.
