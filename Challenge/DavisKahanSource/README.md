# Davis–Kahan 1970 source results

The suites here cover all 29 results in the manuscript's appendix.
Each suite challenges the declarations selected as `canonical_evidence` in the
[reviewed result inventory](../../dev/davis-kahan-1970-formalization-result-inventory.json).
The result IDs in the challenge statements match the manuscript and the
inventory. A result can require multiple declarations to cover its conclusions
or its real and complex branches.

| Result IDs | Configuration stem | Statements checked |
| --- | --- | --- |
| `S2-sin-theta`, `S2-sin-two-theta` | `headline-sine` | Directed single-angle estimate and both clauses of the double-angle estimate at the source norm and unbounded scope |
| `S2-tan-theta`, `S2-tan-two-theta`, `DK-6.3-thm` | `headline-tangent` | Directed and ambient tangent estimates over both fields, with the reviewed source interpretation of tangent definedness |
| `DK-3.1-prop`, `DK-3.2-prop`, `DK-3.3-prop`, `DK-3.4-prop`, `DK-3.1-cor`, `DK-3.5-prop`, `DK-3.2-cor` | `geometry` | Rotation existence and characterization, compact classification and realization, angle eigenspaces, and reversal |
| `DK-3.1-thm` | `classification-complex`, `classification-real`, `realization-complex`, `realization-real` | Classification by angle spectral multiplicity and realization over both fields |
| `DK-4.2-prop` | `geometry` | Basis-angle square-sum extremality in the compact nonacute setting |
| `DK-4.1-prop`, `DK-4.1-cor`, `DK-4.3-prop` | `norm-estimates` | Pointwise and singular-value extremality, restricted displacement, and squared displacement |
| `DK-4.4-prop` | `refutation` | The negation of the printed universal assertion, witnessed in the production proof by a real four-dimensional pair |
| `DK-5.1-thm`, `DK-5.2-thm` | `norm-estimates` | Banach-space and semibounded self-adjoint Sylvester estimates |
| `DK-5.1-lem` | `strong-cutoffs` | Singular-value convergence under projection cutoffs over both fields |
| `DK-6.1-lem`, `DK-6.2-lem`, `DK-6.1-prop`, `DK-6.1-thm`, `DK-6.2-thm`, `DK-6.3-lem` | `norm-estimates` | Direct-sum comparison and converse, reflection pinch, symmetric and generalized sine bounds, and leakage estimate |
| `DK-8.1-thm`, `DK-8.2-thm` | `branch-selection` | Spectral placement, branch existence with compression estimates, block eigenvalue and gauge bounds, and acute branch selection under the printed smallness alternatives |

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
