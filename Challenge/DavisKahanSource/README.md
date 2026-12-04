# Davis–Kahan 1970 source results

The suites here cover all 29 results in the manuscript's appendix.
Each suite challenges the declarations selected as `canonical_evidence` in the
[reviewed result inventory](../../dev/davis-kahan-1970-formalization-result-inventory.json).
The result IDs in the challenge statements match the manuscript and the
inventory. A result can require multiple declarations to cover its conclusions
or its real and complex branches.

| Manuscript result ID | Comparator configurations |
| --- | --- |
| <a name="s2-sin-theta"></a>`S2-sin-theta` | [headline-sine](../../comparator/davis-kahan-source-headline-sine.json) |
| <a name="s2-tan-theta"></a>`S2-tan-theta` | [headline-tangent](../../comparator/davis-kahan-source-headline-tangent.json) |
| <a name="s2-sin-two-theta"></a>`S2-sin-two-theta` | [headline-sine](../../comparator/davis-kahan-source-headline-sine.json) |
| <a name="s2-tan-two-theta"></a>`S2-tan-two-theta` | [headline-tangent](../../comparator/davis-kahan-source-headline-tangent.json) |
| <a name="dk-3.1-prop"></a>`DK-3.1-prop` | [geometry](../../comparator/davis-kahan-source-geometry.json) |
| <a name="dk-3.2-prop"></a>`DK-3.2-prop` | [geometry](../../comparator/davis-kahan-source-geometry.json) |
| <a name="dk-3.3-prop"></a>`DK-3.3-prop` | [geometry](../../comparator/davis-kahan-source-geometry.json) |
| <a name="dk-3.4-prop"></a>`DK-3.4-prop` | [geometry](../../comparator/davis-kahan-source-geometry.json) |
| <a name="dk-3.1-thm"></a>`DK-3.1-thm` | [classification-complex](../../comparator/davis-kahan-source-classification-complex.json), [classification-real](../../comparator/davis-kahan-source-classification-real.json), [realization-complex](../../comparator/davis-kahan-source-realization-complex.json), [realization-real](../../comparator/davis-kahan-source-realization-real.json) |
| <a name="dk-3.1-cor"></a>`DK-3.1-cor` | [geometry](../../comparator/davis-kahan-source-geometry.json) |
| <a name="dk-3.5-prop"></a>`DK-3.5-prop` | [geometry](../../comparator/davis-kahan-source-geometry.json) |
| <a name="dk-3.2-cor"></a>`DK-3.2-cor` | [geometry](../../comparator/davis-kahan-source-geometry.json) |
| <a name="dk-4.1-prop"></a>`DK-4.1-prop` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-4.1-cor"></a>`DK-4.1-cor` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-4.2-prop"></a>`DK-4.2-prop` | [geometry](../../comparator/davis-kahan-source-geometry.json) |
| <a name="dk-4.3-prop"></a>`DK-4.3-prop` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-4.4-prop"></a>`DK-4.4-prop` | [refutation](../../comparator/davis-kahan-source-refutation.json) |
| <a name="dk-5.1-thm"></a>`DK-5.1-thm` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-5.2-thm"></a>`DK-5.2-thm` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-5.1-lem"></a>`DK-5.1-lem` | [strong-cutoffs](../../comparator/davis-kahan-source-strong-cutoffs.json) |
| <a name="dk-6.1-lem"></a>`DK-6.1-lem` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-6.2-lem"></a>`DK-6.2-lem` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-6.1-prop"></a>`DK-6.1-prop` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-6.1-thm"></a>`DK-6.1-thm` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-6.2-thm"></a>`DK-6.2-thm` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-6.3-thm"></a>`DK-6.3-thm` | [headline-tangent](../../comparator/davis-kahan-source-headline-tangent.json) |
| <a name="dk-6.3-lem"></a>`DK-6.3-lem` | [norm-estimates](../../comparator/davis-kahan-source-norm-estimates.json) |
| <a name="dk-8.1-thm"></a>`DK-8.1-thm` | [branch-selection](../../comparator/davis-kahan-source-branch-selection.json) |
| <a name="dk-8.2-thm"></a>`DK-8.2-thm` | [branch-selection](../../comparator/davis-kahan-source-branch-selection.json) |

There are 75 distinct challenged declarations. The two directed tangent
declarations serve both the Section 2 single-angle tangent result and
Theorem 6.3. For Proposition 4.4 the challenge imports the printed proposition
as vocabulary and asks for its refutation. The journal suite separately checks
that its parameterized counterexample implies this refutation.

Conformance modules contain the mathematical signatures and deliberate proof
holes. Each elaborates with the definitions and infrastructure its signatures
need, independently of the declarations it challenges. Leaderboard modules
import the production proofs. The inventory's reviewed source boundaries
determine which clauses must appear here. Comparator checks agreement with the
challenge types and the permitted proof dependencies.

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
