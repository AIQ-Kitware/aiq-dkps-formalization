# DKPS -> TauCeti: contribution and mathematical-lineage census

## Remaining backport work at the November 28 checkpoint

1. **Unbounded real complexification.** Consume the adjoint-domain and
   self-adjointness results from #27308 in
   `ForTauCeti/Analysis/InnerProductSpace/LinearPMap/Complexification.lean`
   and `DavisKahan/SpectralTheory/PartialMap/Complexification.lean`.
   Lean checked the coordinate unitary, equality of the conjugated
   partial maps, and the original adjoint-domain and self-adjointness
   statements in `.lake/native-complexify-l2-transport-probe.lean`.
   The two DKPS square complexification definitions are definitionally
   equal, as checked in `.lake/legacy-complexification-defeq.lean`.
   The probes are scratch files. The comparison sends a native vector
   to `RealComplexification.mk z.ofLp.re z.ofLp.im` and uses
   `LinearPMap.adjoint_conj` and `IsSelfAdjoint.conj`.
   Review the rectangular coordinate, graph, and bounded-operator
   consumers against #27308 and #15668 as the carrier migrates.
   Preserve the downstream resolvent and real spectral-descent
   statements through that migration.
   [#27308 integration](https://github.com/TauCetiProject/TauCeti/commit/cce74b4d30aafda4360154391362d0c16e674116) ·
   [#15668 integration](https://github.com/TauCetiProject/TauCeti/commit/7017e473e2c5d063310ec37389737ae3474f9e23)
2. **Graph cores.** The donor in
   `ForTauCeti/Analysis/InnerProductSpace/LinearPMap/GraphCore.lean`
   has no declaration callers. Its sole import is in
   `DavisKahan/Riccati/UnboundedAdjointRiccati.lean`, which can import
   the native graph-core module directly. The paper's
   `SineTheta/CommonCore.lean` separately assumes density in the graph
   of the trial operator and allows a nonclosed trial operator.
   Mathlib's `LinearPMap.HasCore` requires the closure of the
   restriction to equal the operator. Use the native criterion on
   closed trial operators and preserve the graph-density scope of
   the paper theorem.
3. **Retained-donor review.** Compare the remaining reusable theorems
   against the actual pinned types and the latest accepted TauCeti
   main. Record any same-scope replacements and their proof lineage
   as their consumers migrate. The strict vector-local form bounds and
   Rayleigh–Ritz gap and dimension results still have DKPS proofs.

## November 28 symmetry of partial operators

The Sylvester, sine, tangent, free-beam, Riccati, and real-complexification
arguments use Mathlib's `A.IsFormalAdjoint A` for symmetry on the
operator domain. It quantifies over the same two domain vectors as
the retired DKPS predicate. Lucien-ad-lucem's #5709 supplies
`IsSelfAdjoint.isFormalAdjoint` over `RCLike`. The Section 9 source
declarations keep their names and use the native predicate.
[#5709 integration](https://github.com/TauCetiProject/TauCeti/commit/17b208e829af2afbff0229d277ee13b38add43cb)

The original predicate and unfolding lemma are at `5a34ee3d8` and
`a7084c016` in `ForTauCeti/Analysis/InnerProductSpace/LinearPMap/Closed.lean`,
by Jon Crall and OpenAI GPT-5.6 Thinking in the source header, Kitware,
Apache-2.0. Upstream #5709 develops the shift estimates with the native
Mathlib predicate. DKPS proof descent is unverified.

The pinned dependency also contains sqrt-of-2's #27308 on the
GeneralizedCohomology roadmap. It has formal-adjoint, adjoint, and
self-adjoint transport for `LinearPMap.complexifyL2` on
`WithLp 2 (TauCeti.Complexification E)`, the Hilbert-space carrier
introduced by #15668 for PD-A10. The DKPS carrier is
`RealComplexification E`, using the coordinate product directly. Lean
checked the equality of the square partial maps after unitary
conjugation, and recovered the DKPS adjoint-domain and self-adjointness
statements from the native API in a scratch proof. The consumer
migration remains pending. DKPS proof descent for #27308 is unverified.
[#27308 integration](https://github.com/TauCetiProject/TauCeti/commit/cce74b4d30aafda4360154391362d0c16e674116) ·
[#15668 integration](https://github.com/TauCetiProject/TauCeti/commit/7017e473e2c5d063310ec37389737ae3474f9e23)

The focused and default builds, Challenge, and the result semantic-surface
audit passed with warnings treated as errors. All 1,569 source-census
references resolved and all 17 available Davis–Kahan comparator
signatures matched.

## November 28 Rayleigh–Ritz projection laws

The strict form bounds, Rayleigh–Ritz gap and dimension count, Section 8
branch bounds, and free-beam eigenbasis now use the native PVM laws for
complements, disjoint products, absorption on subsets, and null sets.
Our #17527 adapted the DKPS PVM core, preserving Adam Bornemann's
Spectra ancestry. Our #19005 added downward closure of measurable PVM
null sets using that core. The Section 8 argument uses this operator
null-set law when the whole gap projection is zero.
[#17527 integration](https://github.com/TauCetiProject/TauCeti/commit/fde7c341f8e9b59c5083a87835b330d15581ad8f) ·
[#19005 integration](https://github.com/TauCetiProject/TauCeti/commit/019f1ea2f4d48301568f5b01514068cd0e6b85ff)

The form and norm splits use the orthogonal projection onto the PVM
range from Forgejo #1964 and Mathlib projection identities. The form
split also uses the native domain intertwiner from #41596. The
DKPS donor keeps the strict inequalities for a nonzero domain vector
and the trial-subspace gap and dimension results. The original
Rayleigh–Ritz proofs are at `028207b91ec15a8c178efe95ebbfe75b2e078a52`,
by Jon Crall and Claude Opus 5, Kitware, Apache-2.0. DKPS proof descent
for #1964 is unverified.
[#1964 integration](https://github.com/TauCetiProject/TauCeti/commit/c8bb063fe6bd7a441b156c5cc6e03b027dd29579) ·
[#41596 integration](https://github.com/TauCetiProject/TauCeti/commit/81171bd524be1b4f119bb36877630bb96aaed6f8)

The focused and default builds, Challenge, and the result semantic-surface
audit passed with warnings treated as errors. All 1,569 source-census
references resolved and all 17 available Davis–Kahan comparator
signatures matched.

## November 28 real spectral projection and reduction

The real spectral projection inherits the native complex PVM's
star-projection law by complexification. Mathlib's
`isStarProjection_iff_eq_starProjection_range` now identifies its
orthogonal projection, and Forgejo #1964's
`LinearPMap.isReducing_iff_intertwines_starProjection` supplies reduction
from the descended domain intertwiner. This retains the original
statements over arbitrary complete real Hilbert spaces and measurable
spectral sets. The old range-complement formula follows from the real
projection complement and the general `IsStarProjection.range_one_sub`
law from #1351. Lean checked that realization at the old scope. Mathlib's
`star_isometry` supplies continuity of conjugation on the continuous
symbols used in the Cayley calculus.
[#1964 integration](https://github.com/TauCetiProject/TauCeti/commit/c8bb063fe6bd7a441b156c5cc6e03b027dd29579) ·
[#1351 integration](https://github.com/TauCetiProject/TauCeti/commit/bbe82ab541c0f117f704523a2de411b765f1447b)

The conjugation invariance of the complex PVM and its descent to the real
operator domain remain DKPS results. The retired real range and projection
proofs are at `4fd67f1eb` in
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/Complexification/SpectralDescent.lean`,
by Jon Crall and OpenAI GPT-5.6 Sol, Kitware, Apache-2.0. The native
reduction law is a general result used by this proof. DKPS proof descent
for that law is unverified.

The TauCeti pin advances to `48bd02333f9c`. The 17-commit delta leaves
TauCeti's Mathlib and toolchain inputs unchanged.
[TauCeti pin](https://github.com/TauCetiProject/TauCeti/commit/48bd02333f9c6d89c2923a6c247a6771fba4c023)

The focused and default builds, Challenge, and the result semantic-surface
audit passed with warnings treated as errors. All 1,569 source-census
references resolved and all 17 available Davis–Kahan comparator
signatures matched.

## November 28 bounded spectral truncations and complementary ranges

The bounded Sylvester and tangent truncations use the graph law from
our DKPS-derived #44695 for the action of the centered spectral cut.
Its centered-interval symbol is the native `BoundedBorelFunction.truncate`
of the real coordinate. The native conjugation and indicator laws
give symmetry and absorption by the cutoff on both sides. Lean checked
the retired center-zero formulas on arbitrary bounded Borel sets,
including arbitrary real values of the original bound. The paper
truncation continues to be defined at every real radius.
[#44695 integration](https://github.com/TauCetiProject/TauCeti/commit/391615e058611f8ea2939836b382f716e2095ca4) ·
[#40748 integration](https://github.com/TauCetiProject/TauCeti/commit/398ebfee522278dea8a0b1a492983f55adf4790a) ·
[#40390 move](https://github.com/TauCetiProject/TauCeti/commit/be72fe3dca1430aace55e47bc509068181d1296e)

The #40748 integration by chrisflav also supplies general strong convergence of
spectral projections. The centered, half-line, and reducing-subspace
cutoffs now use it directly to exhaust the relevant ranges (SA-E31).
For the central-band and Section 8 branches, kim-em's #1351 supplies
the orthogonal range of the complementary star projection. The
former Cayley construction module retires with its last lemma.
DKPS proof descent for #40748 and #1351 is unverified.
[#1351 integration](https://github.com/TauCetiProject/TauCeti/commit/bbe82ab541c0f117f704523a2de411b765f1447b)

The extraction manifest preserves the original bounded spectral measure,
complement, and truncation sources at DKPS `1fb7178f5`. The arbitrary-band
domain inclusion and centered norm estimate still serve the free-beam,
double-angle, and Sylvester proofs.

The focused and default builds, Challenge, and the result semantic-surface
audit passed with warnings treated as errors. All 1,569 source-census
references resolved, and the 17 available Davis–Kahan comparator signatures
matched.

## November 28 native Stone group and the Yosida limit

DKPS now selects the unitary group from lucien-ad-lucem's Stone theorem
in #5881. Its Stone generator is the original self-adjoint partial
operator by scalar normalization. The former pointwise `limUnder`
construction, separate proofs of the group laws and continuity, and
dominated-convergence proof of the generator retire.
[#5881 integration](https://github.com/TauCetiProject/TauCeti/commit/db15f9f89f66d790d00f05c58caa7f1d0664f82d)

For SA-E25–E27 and SA-E29, DKPS identifies the group with the original
Yosida limit. The approximants converge on the operator domain by our
#28079. The contraction resolvent identity transfers that convergence
to the resolvents at 1. Trotter–Kato from kim-em's Forgejo #738 gives
strong convergence for nonnegative time, and unitarity gives negative
time. A Lean scope check showed that every Stone group for the same
operator equals the old DKPS group. Our #30736 still supplies the
Cauchy bound used for uniform convergence on bounded time sets. The
Yosida identification is a DKPS result combining these accepted inputs.
[#28079 integration](https://github.com/TauCetiProject/TauCeti/commit/958ea898407ffa3925584ae4cf2a58517097f911) ·
[#738 integration](https://github.com/TauCetiProject/TauCeti/commit/8adbff176e7b1f623675f18e6e7535678f2b9324) ·
[#30736 integration](https://github.com/TauCetiProject/TauCeti/commit/f0f7c4b96aba257ab68e23f04a4e2bbd141b0532)

The spectral-projection commutation (SA-E30), restricted flow, and
Hilbert–Schmidt Sylvester consumers use the selected group. The
domain-vector integral identity and displacement bound follow from
the native orbit derivative. The bounded exponential facade retires
through the native derivative, unitarity, and commuting Duhamel laws.
The former proofs are at `423b96cb0` in the Yosida, Stone uniqueness,
and skew-adjoint exponential modules. The extraction manifest preserves
Kitware authorship and the earlier Spectra ancestry. DKPS proof
descent for #5881 and Forgejo #738 is unverified.

The focused and default builds, Challenge, and the Hilbert–Schmidt
Sylvester and result semantic-surface audits passed with warnings
treated as errors. All 1,569 source-census references resolved, and the
17 available Davis–Kahan comparator signatures matched.

## November 28 finite singular values and nuclear trace

The squared singular-value perturbation proof retires. Factoring the
difference of squares reduces it to TauCeti's Weyl bound (OI-A50, #14820) and
the pointwise singular-value bounds. The Lean scope check recovers the
original rectangular `RCLike` statement. Its `Fin n` index forces positive
source dimension and supplies the nonnegativity of the unsigned growth
constant. The native Weyl bound itself is valid at every natural index.
[#14820 integration](https://github.com/TauCetiProject/TauCeti/commit/561df1ec2196f312ef0c607bdfe3e202535374c1)

The Procrustes cross-term and positive Ky Fan additivity proofs use the
trace of the modulus from #46215 and the full Ky Fan sum identity from
#14442 directly. The separate contraction-energy proof follows from
#43341's trace duality at the same operator in both slots, together with
the orthonormal-basis trace formula. DKPS proof descent for these native
results is unverified. The selected polar unitary in the Procrustes
statement still covers singular overlaps.
[#46215 integration](https://github.com/TauCetiProject/TauCeti/commit/d81b59c694a9155b934108465cc1c824cf458226) ·
[#14442 integration](https://github.com/TauCetiProject/TauCeti/commit/09e43a78d09cdef107d8604de0517331119edd6e) ·
[#43341 integration](https://github.com/TauCetiProject/TauCeti/commit/b01b009b08f6340c9d6d0c383eb0095ce2b4f9ba)

Mathlib's isometric conjugation law now supplies symmetry for the reflected
operator in the mirror-defect bound. Its characteristic polynomial law
and the sorted-eigenvalue characterization recover the retired local
min–max conjugation proof. The donor retains the Gram identity for the
chosen kernel-completed unitary. Original declarations and authorship are
recorded in the extraction manifest at DKPS `f8809f517`.

The focused and default builds, Challenge, and the result semantic-surface
audit passed with warnings treated as errors. All 1,569 source-census
references resolved. The 17 available Davis–Kahan comparator signatures
and the Yu–Wang–Samworth comparator signature matched.

## November 28 Sylvester shifts, Lyapunov bounds, and compact eigenvalues

The bounded interval/exterior proof, both ordered-cutoff orientations, and the
abstract ideal-seminorm argument use the native Sylvester shift law. It holds
over any nontrivially normed field and also covers the original real shifts
on Hilbert spaces. #16061 introduced the law for SSP-B09/B10. That integration
acknowledges the DKPS implementation and states that its own proof was written
independently. #2441 moved the law to `Sylvester/Basic.lean`.
[#16061 integration](https://github.com/TauCetiProject/TauCeti/commit/2b165f38aebf1b6b7eab7245a13bc8d09c699b93) ·
[#2441 integration](https://github.com/TauCetiProject/TauCeti/commit/e5d890fd73f8e616241142c58517ef7212010e18)

The local symmetric operator-norm Lyapunov specialization retires. #15457
covers unequal quadratic-form bounds without symmetry or completeness and
explicitly states that it did not use the related DKPS proposal #13873.
#20918 broadens the codomain to seminormed spaces. The local polar-absorption
and arbitrary operator-seminorm bounds continue to serve their distinct
hypotheses. The retired proofs and authorship are recorded in the extraction
manifest with source anchors at DKPS `5f6c5128d`.
[#15457 integration](https://github.com/TauCetiProject/TauCeti/commit/62b0d68cf25a70f0dff773f6777a587f2ca62fc9) ·
[#20918 integration](https://github.com/TauCetiProject/TauCeti/commit/05bd109a17f263f075387c6b2a7ac958f3dd3119)

The real and complex free-beam eigenvalue proofs use
`IsCompactOperator.finite_eigenvalues_norm_ge` from BanachAlgebras #30636.
The theorem covers compact operators on incomplete normed spaces without
self-adjointness. #45035 removes completeness of the scalar field. The same
finiteness result serves the local proof that an injective compact
self-adjoint operator on an infinite-dimensional Hilbert space has arbitrarily
small nonzero eigenvalues. The retired orthogonal-eigenvector proof is at
`5f6c5128d:ForTauCeti/Analysis/InnerProductSpace/CompactSelfAdjointClassification.lean`
by Jon Crall and Claude Opus 5, Kitware, Apache-2.0. DKPS proof descent for the
native result is unverified.
[#30636 integration](https://github.com/TauCetiProject/TauCeti/commit/5307ffc99cf9c62ecc5442e1f592c4c63ffdebc9) ·
[#45035 integration](https://github.com/TauCetiProject/TauCeti/commit/992edecfae7c95e9881c0850d1851fe66eb5bb6f)

DKPS advances TauCeti to `32f43847ab4f7c49dc9b24d445f9a6e42e223e2a`
with Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and Lean
v4.37.0-rc1. The real-spectrum symbol equivalence imports
`BoundedBorel/Basic.lean` after the #40390 move.
[#40390 integration](https://github.com/TauCetiProject/TauCeti/commit/be72fe3dca1430aace55e47bc509068181d1296e) ·
[TauCeti pin](https://github.com/TauCetiProject/TauCeti/commit/32f43847ab4f7c49dc9b24d445f9a6e42e223e2a)

The focused build (9,873 jobs), default build (22,806 jobs), and Challenge
with the unbounded and semantic-surface audits (22,522 jobs) passed without
warnings. A Lean probe recovered the retired divided Lyapunov bound.
All 1,569 source-census references resolved and all 17 available comparator
signatures matched. The name checker reported the same 28 baseline findings.

## November 28 bounded inverses and Rayleigh norm bounds

The bounded Sylvester engine, centered spectral witness, and lower-frame
package now express invertibility with `IsUnit` and use `Ring.inverse`.
The parallel `BoundedInverseData` record and conversion helpers are retired.
The paper's bound/inverse separation and both orientations retain their
original real and complex scope. The Neumann-series terms and estimates that
only use the inverse operator now take the operator without a proof argument.

The coercive filled truncation uses our #26821 for the invertibility and
lower norm bound, and #23186 for the same sharp bound on the inverse norm.
The reversed Sylvester estimate uses #23186's unit and inverse laws for the
adjoint. Its general bounded-below and injective-adjoint criterion replaces
the closed-range argument for a non-real spectral shift. Mathlib supplies
inverse spectral mapping and self-adjointness of the inverse. #23186 landed
under Toeplitz T4. DKPS proof descent for its supporting lemmas is unverified.
[#26821 integration](https://github.com/TauCetiProject/TauCeti/commit/d6c3a1ba75228691ecd81d6fd8c89ad620b322eb) ·
[#23186 integration](https://github.com/TauCetiProject/TauCeti/commit/4ab4d9bf0d16c97a2853c7df8f2553f84edc410f)

The norm bound for symmetric quadratic forms now uses AxelDlv00's
`ContinuousLinearMap.norm_le_of_forall_norm_eq_one_abs_re_inner_map_self_le`
from Poincare3D #44611. The local Rayleigh-quotient proof retires, including
its uses in the Sylvester and tangent estimates. The accepted result
works for arbitrary `RCLike` and incomplete ambient spaces. DKPS proof
descent is unverified. The extraction manifest records the retired
declarations and original proof anchors at DKPS `2522fcc3c`.
[#44611 integration](https://github.com/TauCetiProject/TauCeti/commit/e1344cca7c70766f1652c083df144d1a92c1fe44)

The focused build (9,839 jobs), default build (22,802 jobs), and Challenge
with the unbounded and semantic-surface audits (22,518 jobs) passed without
warnings. All 1,569 source-census references resolved, all 17 available
comparator signatures matched, and the name checker reported the same 28
baseline findings.

## November 28 bounded polar perturbation and projection intertwining

The reflection of each projection range turns projection intertwining
into an isometric conjugation identity. The Davis–Kahan proof now uses
`ContinuousLinearMap.polarFactor_conj` and retains the nonacute and singular
cases. The same integration's `modulus_conj`, with the positive modulus
identity from #16606, identifies the positive part of a unitary factorization.
#33543 added the conjugation laws for MorseTheory M2. DKPS proof descent
for these laws is unverified.
[#33543 integration](https://github.com/TauCetiProject/TauCeti/commit/7e361e004a9036cf8d369f62322e8ffa1163c13a) ·
[#16606 integration](https://github.com/TauCetiProject/TauCeti/commit/cba89f5f3f73db38aa148246fac841cfbead5e99)

The commuting-correction and Schatten proofs use `polarFactor` directly.
Its uniqueness for a coercive positive factor follows from native modulus
inversion (#16936) and coercive invertibility from our #26821. The local
Sylvester perturbation bound with unequal coercivity constants stays at
its original complete `RCLike` scope.
[#16936 integration](https://github.com/TauCetiProject/TauCeti/commit/3266a7a2637755febeecd0484d578678a508d44e) ·
[#26821 integration](https://github.com/TauCetiProject/TauCeti/commit/d6c3a1ba75228691ecd81d6fd8c89ad620b322eb)

The complete rectangular complex Gram-defect estimate uses
`norm_sub_factorThru_le` (#15884, PD-B40) at the modulus. The new operator
bound also covers singular modulus, and the old pointwise bounds follow
from the operator norm. The local modulus-to-Gram comparison and the exact
pointwise distance identity for invertible modulus remain. Mathlib's
square-root invertibility criterion replaces the local modulus wrapper.
#15884 cites Conway's bounded polar decomposition and describes no
vendoring. DKPS proof descent for the factor-distance estimate is unverified.
The extraction manifest records the retired names at DKPS `77686938f`.
[#15884 integration](https://github.com/TauCetiProject/TauCeti/commit/49f08052cb4ccc5890997fb09407a8d58f8105dc)

The focused build (10,559 jobs), default build (22,800 jobs), and Challenge
with the semantic-surface audit (22,514 jobs) passed without warnings. All
1,569 source-census references resolved and all 17 available comparator
signatures matched. The name checker reported the same 28 baseline findings.

## November 28 self-adjoint completion and block-diagonal operators

The damping step in the self-adjoint column completion uses the rectangular
block sum and its operator-norm formula from #16591. The Julia involution
uses the diagonal identity from SpectralFlow #630. The first-coordinate
inclusion uses the `WithLp` product inclusion and the norm bound from #19911.
DKPS proof descent for these supporting results is unverified.
[#16591 integration](https://github.com/TauCetiProject/TauCeti/commit/9f4f16e736b8076136ac7ad1939a0849e7afc915) ·
[#630 integration](https://github.com/TauCetiProject/TauCeti/commit/40822675c0a7f156b9534f0f95edf0087bed8475) ·
[#19911 integration](https://github.com/TauCetiProject/TauCeti/commit/3d6be50c3e1bb7de06755bd878a27a736c2e4817)

For the Gramians of the column, the contraction criterion from
BanachSpaceTheory #36625 replaces the separate positivity and squared-norm
argument. Mathlib supplies norm invariance and self-adjointness under
isometric transport, and the two contractive maps used to identify the
Section 8 restriction norm. The local completion theorem still supplies the
off-diagonal Julia construction and the extension with exactly the
restriction norm on a complemented subspace. The theorem hypotheses,
including the incomplete-ambient scope of the restriction norm identity,
stay at their original scope.
[#36625 integration](https://github.com/TauCetiProject/TauCeti/commit/45560b5ffe4f5329f936acc98c3cf16574e1a982)

The retired lemmas and proofs are preserved at DKPS `8b40bd0fb` under
`ForTauCeti/Analysis/InnerProductSpace/Polar/SelfAdjointCompletion.lean`,
originally introduced in `18b05ce57`. Jon Crall and Claude Opus 5,
Kitware copyright, Apache-2.0.

The focused Section 8 build, default build (22,800 jobs), and Challenge
with the semantic-surface audit (22,514 jobs) passed without warnings.
All 1,569 source-census references resolved, and all 17 available
comparator signatures matched. The static name checker reported the
same 28 findings as the baseline.

## November 28 trial-map polar factorization

The finite trial-map proofs consume `LinearMap.polarIsometry`,
`operatorAbsEquiv`, and the inverse-coordinate composition bound from
#16080 (PA-B18 and PA-B36–B39). The coordinate cosine uses the native
finite modulus and its singular-value identity. The source-facing norm
and Gram lower bounds move into the Davis–Kahan trial-map module, and
the duplicate factorization module retires. The trial-map estimates
keep their original rectangular `RCLike` scope and conditioning constant.
#16080 cites Horn and Johnson and reports no vendoring. DKPS proof
descent is unverified.
[#16080 integration](https://github.com/TauCetiProject/TauCeti/commit/18681919170b67de8799d152b7a29a9a6a315889)

The bounded real and complex cases now share a construction from
`ContinuousLinearMap.modulus` (#16606, PD-A36–A45 and A48), its ring
inverse, and `ContinuousLinearMap.polarFactor` (#16936). The positive
lower frame bound gives a closed range and the original inverse norm
estimate. The paper-facing package keeps the Gram inverse and the
identity case for an isometric trial map. #16936 uses the native Gram
factor construction and has transitive DKPS ancestry through its
partial-isometry dependency.
[#16606 integration](https://github.com/TauCetiProject/TauCeti/commit/cba89f5f3f73db38aa148246fac841cfbead5e99) ·
[#16936 integration](https://github.com/TauCetiProject/TauCeti/commit/3266a7a2637755febeecd0484d578678a508d44e)

The extraction manifest records the retired finite declarations and
the original bounded real and complex proofs at DKPS `8c1a82e68`.
The 19 new TauCeti commits through `b4f07355dff5` were checked for
relevant additions. The summing-operator and Euclidean truncation
results in #42991 have no matching maintained DKPS proof in this slice.
[TauCeti comparison](https://github.com/TauCetiProject/TauCeti/compare/1a9b19322ec2d40d4988681b5d23f778d240e6b8...b4f07355dff5247676a8ca6f3ba39d26e14385fb)

The focused build, default build (22,800 jobs), and Challenge with
the semantic-surface audit (22,514 jobs) passed without warnings.
Lean checked pointwise agreement of the old and new finite factors.
All 1,569 source-census references resolved, and all 17 available
comparator signatures matched. The static name checker reported the
same 28 findings on the baseline and the migrated tree.

## November 28 finite frames, rectangular Gram spectra, and modulus symmetry

Perfect Quench now uses TauCeti's finite-family Gram operator, its matrix
identification, and both directions of the lower frame bound argument. The
same finite-dimensional, real configuration statements apply at the same
indices. #14569 covers PA-A01–A12 and reports writing the API from
Christensen's standard definitions. DKPS proof descent is unverified.
#39969 moved the accepted API into `Frame/Basic`.
[#14569 integration](https://github.com/TauCetiProject/TauCeti/commit/e9093218a7223738a4337c7069078cc5c79d10a1) ·
[#39969 integration](https://github.com/TauCetiProject/TauCeti/commit/5c00f72476932349ceb9d54efb112628a05a797d)

Independent #13839 covers PD-C07/C08. Its composition eigenspace equivalence
handles unit scalars over a commutative ring, and its sorted Gram spectra and
squared-singular-value results apply to rectangular `RCLike` maps. These retire
the local multiplicity and spectrum comparison proofs. Yu–Wang–Samworth uses
Mathlib's adjoint compositions and symmetry facts and the native squared spectra
at every ambient index. The arbitrary-frame and Frobenius numerator bounds stay
paper-facing. The local quadratic-floor theorems for arbitrary rectangular maps
and the counting facts for unequal tuple lengths remain available.
[#13839 integration](https://github.com/TauCetiProject/TauCeti/commit/0229509ce8dcd20951f52978eb5e6b20f595ea47)

Direct rotation applies Mathlib's `CFC.abs_star` through the finite-to-CFC
modulus comparison from #16523. The unused finite sign symmetry also retires
through the comparison from our #20358 (PD-A47) and the rectangular bounded
`ContinuousLinearMap.modulus_neg` in #17050. DKPS proof descent for the
bounded sign lemma is unverified. The selected unitary completion remains
available for singular square maps.
[#16523 integration](https://github.com/TauCetiProject/TauCeti/commit/893678359b586eace5dfe8ce192eb8a725406cb6) ·
[#20358 integration](https://github.com/TauCetiProject/TauCeti/commit/f4a3266bdf016c565840d069c5db06eb5352ddd1) ·
[#17050 integration](https://github.com/TauCetiProject/TauCeti/commit/e36963f4148ed374ed24fcac1fe1953e93b69982)

The extraction manifest links the retired names to their sources at DKPS
`c133b8aa7`, including `FiniteFrame.lean`, `Gram/Operator.lean`,
`RectangularSingularValues.lean`, and `Polar/Decomposition.lean`. The
Yu–Wang–Samworth census now points to the native Gram statements.

The focused build, default build (22,802 jobs), and Challenge with the
Davis–Kahan semantic-surface audit (22,516 jobs) passed without warnings.
The Yu–Wang–Samworth declaration probe passed, all 1,569 Davis–Kahan
census references resolved, and all 17 available comparator signatures matched.

## November 28 spectral bands and form bounds

A self-adjoint partial operator with spectrum in a bounded interval
now has its bounded realization built from TauCeti’s centered spectral
cut plus the midpoint. The native graph theorem gives the full domain
and identifies the action there. Its norm bound gives the sharp
centered estimate. Integration #44695 adapts the DKPS donors and
credits Spectra for the cut-off reciprocal used in its gap inverse.
The spectral-support and half-line form laws from roed-math’s #41596 give the two
interval form bounds directly on the unbounded operator domain.
[#44695 integration](https://github.com/TauCetiProject/TauCeti/commit/391615e058611f8ea2939836b382f716e2095ca4) ·
[#41596 integration](https://github.com/TauCetiProject/TauCeti/commit/81171bd524be1b4f119bb36877630bb96aaed6f8)

The bounded upper form bound in the Part III presentation keeps its
`RCLike` scope and applies the native pointwise theorem from the
DKPS-derived #28078. Both global donor wrappers retire. The resolvent
sandwich uses native positivity of a symmetric operator with a zero
lower form bound, from #13871, to turn the upper form bound into an
order inequality. Its domain-specific sandwich arguments remain in
DKPS.
[#28078 integration](https://github.com/TauCetiProject/TauCeti/commit/f51ebb785dd4b3421cbd1442884fba30d5775364) ·
[#13871 integration](https://github.com/TauCetiProject/TauCeti/commit/b73f7898d5854ded5adbc9fa738a8f150c039724)

The partial-map real spectrum imports now go directly to TauCeti.
Mathlib’s injective image membership law discharges the remaining
cast bookkeeping in the resolvent sandwich, and its scalar-tower
spectrum law converts the real spectrum in Section 8.
[#22201 integration](https://github.com/TauCetiProject/TauCeti/commit/6d8167214e34885dc4b864f2873735adcdaa97ec) ·
[Mathlib scalar-tower spectrum law](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Algebra/Algebra/Spectrum/Basic.lean)

The focused build (10,225 jobs), default build (22,806 jobs), and
Challenge with the semantic-surface audit (22,516 jobs) passed
without warnings. All 1,569 source-census references resolved and
all 17 available Davis–Kahan comparator signatures matched.

## November 28 finite compressions in strong-cutoff convergence

Strong convergence of orthogonal cutoffs now gives convergence of
each approximation number by compressing first to a finite source.
TauCeti’s #15423 supplies a compression approximating the chosen
singular value and bounds every compressed singular value by its
ambient counterpart. On that fixed source, Mathlib’s
`Module.Basis.exists_opNorm_le` turns pointwise convergence into
norm convergence. Native singular-value continuity from #14501
then gives the required lower bound. The explicit min–max
hypothesis still permits incomplete sources and targets.
[#15423 integration](https://github.com/TauCetiProject/TauCeti/commit/abc7ac35a2fa3a5e87ddcac3b6e3209aa7e6cd6d) ·
[#14501 integration](https://github.com/TauCetiProject/TauCeti/commit/0095123bf736b0ed2b5df5986ee34f1b6640f0ea) ·
[Mathlib basis bound](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/Normed/Module/FiniteDimension.lean)

For complete sources, the accepted converse min–max theorem
supplies the input over every `RCLike` field. This retires
`HasApproximationNumberStrongCutoff` and the real and complex
cutoff wrappers. Lemma 5.1 retains its paper-numbered witnesses
over both fields. The ordered Sylvester arguments share one
target-side Ky Fan limit proof via adjoint invariance. DKPS retains
the strong-cutoff convergence argument. Proof descent from DKPS
for #15423 remains unverified.

The focused build (10,200 jobs), default build (22,808 jobs), and
Challenge with the semantic-surface audit (22,518 jobs) passed
without warnings. All 1,569 source-census references resolved and
all 17 available Davis–Kahan comparator signatures matched.

## November 28 strong operator cutoffs and projection geometry

The approximation-number cutoffs use Mathlib's pointwise operator
topology and `LinearMap.IsSymmetricProjection`. The norm bound
comes from the orthogonal projection onto the operator's range.
The local `StronglyTendsto`, `IsOrthogonalProjectionMap` and its
two norm proofs retire. This preserves the result for arbitrary
filters and for incomplete spaces supplied with the min–max
localization hypothesis. The Sylvester cutoff interface and the
real and complex paper endpoints use the same representations.
[Mathlib pointwise topology](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Algebra/Module/Spaces/PointwiseConvergenceCLM.lean) ·
[Mathlib range-projection API](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean)

TauCeti's symmetric-projection Pythagoras theorem now supplies
the squared-norm identity for both filled-truncation proofs.
That theorem landed in #46201 for the ShortGRH roadmap. The
integration credits grh-lean for the broader development and
Mathlib for the subspace form of Pythagoras. The complex spectral
cutoff and the finite-basis cutoff use the star-projection facts
from the projection-valued measure integration #17527
(SA-B14–B23) and coordinate-projection integration #955,
respectively. DKPS proof descent for these facts is unverified.
[#46201 integration](https://github.com/TauCetiProject/TauCeti/commit/c690a1f9afa9f2f0f592d227b28af8329ec56017) ·
[#17527 integration](https://github.com/TauCetiProject/TauCeti/commit/fde7c341f8e9b59c5083a87835b330d15581ad8f) ·
[#955 integration](https://github.com/TauCetiProject/TauCeti/commit/3e24855a4c3798ddef16cfb39ab90ff2fe18247c)

The focused build (10,387 jobs), default build (22,814 jobs), and
Challenge with the semantic-surface audit (22,524 jobs) passed
without warnings on TauCeti `007b3a1150`. All 1,569 source-census
references resolved against `DavisKahan.All`, and all 17 available
Davis–Kahan comparator signatures matched.

## November 28 pointwise singular-value comparison and min–max thresholds

The Section 8 form-order comparison now uses
`ContinuousLinearMap.singularValue_le_mul_of_forall_norm_apply_le`
from independent #19914 (OI-A31). The more general DKPS comparison
for incomplete target spaces uses the same theorem after embedding
both targets in their Hilbert completions. Chrisflav's #41817
supplies invariance of each approximation number under this
embedding. The comparison still takes independent target universes
and retains its original source assumption. #41817 credits
Pietsch and Mario Ullrich's Lean-SNumbers, with DKPS proof descent
unverified.
[#19914 integration](https://github.com/TauCetiProject/TauCeti/commit/d3ad04e10d1834815f9ae5334183df440221a0e3) ·
[#41817 integration](https://github.com/TauCetiProject/TauCeti/commit/a93bea8395fb831b71181b755119bafc1a593001)

The Gram-square, block-sum and infinite-trial proofs apply the
native min–max witness and coercive lower bound directly. This
retires the DKPS threshold biconditional assembled from the two
directions. The least-upper-bound statement for approximation
numbers of the actual finite restrictions remains available,
including its challenge signature.
[#15423 integration](https://github.com/TauCetiProject/TauCeti/commit/abc7ac35a2fa3a5e87ddcac3b6e3209aa7e6cd6d)

The focused build (9,429 jobs), default build (22,814 jobs), and
Challenge with the semantic-surface audit (22,524 jobs) passed
without warnings at TauCeti `007b3a1150`. All 1,569 source-census
references resolved and all 17 available Davis–Kahan comparator
signatures matched.

## November 28 rectangular Ky Fan localization

The approximate orthonormal-pairing theorem used in Section 1 now
obtains one finite compression for the first `k` singular values
from TauCeti's #15423 (OI-A38, OI-A40, OI-A47). Enlarging the source
by the span of the given source family and the target by the span
of the given target family retains the dimension needed for the
finite rectangular Ky Fan theorem. The final pairing, the
tolerance and the scalar and completeness hypotheses are the same.
The codomain compression uses the existing contractive
split-embedding law, including on incomplete ambient spaces.
#15423 cites Pietsch and Gohberg–Krein. DKPS proof descent is
unverified.
[#15423 integration](https://github.com/TauCetiProject/TauCeti/commit/abc7ac35a2fa3a5e87ddcac3b6e3209aa7e6cd6d)

The focused build (8,233 jobs), default build (22,812 jobs), and
Challenge with the semantic-surface audit (22,522 jobs) passed
without warnings at TauCeti `007b3a1150`.

## November 28 complete Hilbert–Schmidt families and rank cutoffs

David Roe's #18952 supplies the complete Hilbert–Schmidt family for
real and complex rectangular operators (OI-B22, OI-B41, OI-B84).
Its gauge and finite carrier cover the two local families assembled
through `SymmetricOperatorIdealFamily.ofCore`. Those families and
their separate completeness proofs retire. The tensor representation
still serves the paper's Sylvester proof, and the independent lemmas
about preserving the real copy remain available. The paper's
finite-square-energy operator-norm comparison applies TauCeti's
`ContinuousLinearMap.norm_le_hilbertSchmidtNorm` from independent
#16010. #18952 cites Reed–Simon and Simon and reports no vendored
formalization.
[#18952 integration](https://github.com/TauCetiProject/TauCeti/commit/500c1c63dd36ad91b1b0955738b749ee0f39109e) ·
[#16010 integration](https://github.com/TauCetiProject/TauCeti/commit/0a4ee4102c6ab9af0285c16cf172b60f0dbac162)

Finite-rank square energy, rank-one normalization, and the real and
complex directed tangent proofs now apply the native rank and
domain-dimension zero laws for singular values. The native laws
return a nonnegative real equality, which is coerced at real-valued
callers. Four scalar forwarding declarations retire. #14589
explicitly reports independent development from the DKPS bulk port
#13866.
[#14589 integration](https://github.com/TauCetiProject/TauCeti/commit/c83058a3d5ab008a376e25d7330650b5bcec8179)

The focused build (10,141 jobs), default build (22,812 jobs), and
Challenge with the semantic-surface audit (22,522 jobs) passed without
warnings at TauCeti `007b3a1150`. All 1,569 source-census references
resolved and all 17 available Davis–Kahan comparator signatures matched.
The foundation register passed its Lean probe. The aggregate generator
comparison against the prior commit found only the removed import
and no new findings.

## November 28 finite Hilbert-basis cutoffs

The Hilbert–Schmidt cutoff results now use `HilbertBasis.projection`
from Kim Morrison's Forgejo #955, including its finite sums and
its values on basis vectors. The finite projection agrees with
the previous star projection onto the span of the selected vectors.
That equality was checked for an arbitrary Hilbert basis, which
supplies completeness when needed. The local projection definition,
span instance, and projection and expansion wrappers retire.
The rank bound uses harahu's range formula from #44740.
[Forgejo #955 integration](https://github.com/TauCetiProject/TauCeti/commit/3e24855a4c3798ddef16cfb39ab90ff2fe18247c) ·
[#44740 integration](https://github.com/TauCetiProject/TauCeti/commit/a27413496eb0c8ecd3e0b5c4e429cd3675e1a37b)

For an arbitrary finite-dimensional domain subspace the cutoff's square
energy follows from the coisometric invariance in #16410 (OI-C16).
For a coordinate cutoff it is the partial sum of the original column
energy, so its supremum follows from the nonnegative series formula
even at infinite energy. The strong convergence net still ranges
over every finite set of basis indices. The singular-value convergence
continues to allow an incomplete codomain. The integrations establish
the native APIs, with DKPS proof descent unverified.
[#16410 integration](https://github.com/TauCetiProject/TauCeti/commit/10743de6bdc505042bdc74b6ed1bf1717003e617)

The focused build (9,627 jobs), default build (22,814 jobs), and
Challenge with the semantic-surface audit (22,524 jobs) passed without
warnings at TauCeti `007b3a1150`. All 1,569 source-census references
resolved and the 17 available Davis–Kahan comparator signatures matched.

## November 28 Hilbert–Schmidt column energy and Lemma 6.3

The paper's squared-approximation-number energy now connects directly to
`ContinuousLinearMap.hilbertSchmidtEnergy` through the reconciliation from
#16622 (OI-B90). The local column energy, its adjoint and basis-independence
facades, and the unused summability and square-root presentations retire.
The native square-summability and real column-sum laws are in
`HilbertSchmidt.Columns` (#16160) and `HilbertSchmidt.Basic` (#46753).
Theorem 6.2 and the tensor and ideal proofs use the single reconciliation.
The finite-basis cutoff and strong-convergence results remain in DKPS.
[#16622 integration](https://github.com/TauCetiProject/TauCeti/commit/cbeaee9f03627f5c09da950d62a5cf7af049e10d) ·
[#16160 integration](https://github.com/TauCetiProject/TauCeti/commit/b035df48349600153bb6096a840e6b9acff91a08) ·
[#46753 integration](https://github.com/TauCetiProject/TauCeti/commit/32ff1cb530ef1e94e4c330d30946f13947b6a4b2)

Li Xuanji's #16348 (OI-C18–OI-C20) supplies the source-domain Pythagorean
split of Hilbert–Schmidt energy, including infinite energy. Both scalar
forms of Lemma 6.3 use the same leakage proof with this split. The
complex-only column calculation, real complexification detour, and
explicit energy-split hypothesis retire. The paper statements keep
their exact real and complex scopes. The census now describes their
off-block operator-norm conclusion. #16348 cites Reed–Simon and Simon
and reports no vendored formalization. DKPS proof descent for the
reconciliation and column lemmas is unverified.
[#16348 integration](https://github.com/TauCetiProject/TauCeti/commit/5ee574142898c3b03d5b12640d277ca9d75cd877)

The focused build (9,617 jobs), default build (22,812 jobs), and
Challenge with the semantic-surface audit (22,522 jobs) passed without
warnings at TauCeti `007b3a1150`. All 1,569 source-census references
resolved and the 17 available Davis–Kahan comparator signatures matched.

## November 28 polar alignment, Hilbert–Schmidt restriction, and projections

The Acharyya configuration perturbation proof now uses
`LinearMap.exists_linearIsometryEquiv_comp_operatorAbs_eq_and_norm_apply_sub_le`
for its alignment. The theorem handles every Gram defect, including singular
maps, so the separate large-defect Procrustes argument and three local
near-isometry statements retire. The two historical factor-two statements keep
their finite real paper and challenge scope, including zero dimensions. Their
linear-map proof uses the same sharp native bound. The independent development
disclosure and original DKPS source are recorded in the November 1 entry.
[#16127 integration](https://github.com/TauCetiProject/TauCeti/commit/2b69ec4d366e7d65e006370c54e65109a08a02b9)

The real and complex Theorem 6.2 projected residual bounds now use
`ContinuousLinearMap.hilbertSchmidtNorm_comp_le_right`. It applies in
arbitrary complete Hilbert dimensions with finite energy on the middle
space. The local two-sided contraction wrapper retires. The donor keeps
pointwise Fatou for a Hilbert basis of an incomplete domain and real-norm
negation. Kim Morrison added the one-sided bounds for the
AmenableTracesOnCStarAlgebras roadmap in Forgejo #3687, deriving them
from the native energy inequalities. DKPS proof descent is unverified.
[Forgejo #3687 integration](https://github.com/TauCetiProject/TauCeti/commit/a769a112e152bdaa9b74db962bc84427ab356646)

The Acharyya cross-energy symmetry proof now uses the coordinate-subtype
eigenblock sine formula and family symmetry from #16089. The local
`Fin d` block enumeration, cross-sum proof, and unused squared-sine
presentation of projector distance retire. The formula for any second
orthonormal family over the first block covers different coordinate
selections after reindexing. The arbitrary-two-basis projector-distance
identity in `Projection.Geometry` remains a separate result. #16089
explicitly reports independent implementation from DKPS #13864.
[#16089 integration](https://github.com/TauCetiProject/TauCeti/commit/f1031b9e4fc722623197777fbb84d58909c46d35)

Finite sine-theta localization now uses
`LinearMap.IsSymmetric.starProjection_apply_comm` from #16545. The
native result has the same incomplete-ambient scope for a subspace
admitting an orthogonal projection, with the equality reversed. The
local split-vector commutation proof retires. The integration cites
Davis–Kahan and Bhatia and reports no vendored formalization.
[#16545 integration](https://github.com/TauCetiProject/TauCeti/commit/a2a2c9a9ba5c5d4e8a8dbb9ad641f17058b29206)

The focused build (19,697 jobs), default build (22,812 jobs), and
Challenge with the semantic-surface audit (22,522 jobs) passed without
warnings at TauCeti `007b3a1150`. All 1,569 source-census references
resolved and all 20 available comparator signatures matched.

## November 28 ideal moduli, diagonal angle data, and nuclear trace

The rectangular modulus gauge and membership proofs now use
`OperatorIdealFamily.gauge_modulus` from chrisflav's #27674.
The sine-theta presentation obtains its real equality by applying
`ENNReal.toReal`. The same law replaces singular-value expansions in
the signed-root and fixed-modulus compactness proofs, with infinite
gauges still allowed. The local rectangular modulus module and the
real and square forwarding theorems retire. The free-data square ideal
has a separate factorization argument.
[#27674 integration](https://github.com/TauCetiProject/TauCeti/commit/4d7402dd106a902f4b66aea0d7a0017e6b9b188d)

Halmos angle sequence realization uses `lp.isSelfAdjoint_diagonalCLM_iff`
from the same integration, whose index type is arbitrary. The accepted
diagonal multiplier multiplication, addition and one laws give
commutation and the Pythagorean equality directly from the coefficients.
This retires the last local diagonal theorem and its module. The
original angle sequence is arbitrary before imposing Corollary 3.1's
compactness and ordering hypotheses. The October diagonal and
approximation-number provenance is recorded separately under #15706.
DKPS proof descent for #27674 is unverified.
[#15706 integration](https://github.com/TauCetiProject/TauCeti/commit/bab29bb854c90d9b9565ccf87c28b09841e78154)

The finite rectangular Gram nuclear norm uses the real trace of the
modulus from #46215 and the orthonormal-basis trace formula from #14442,
now in `Trace.Free` after #44637. The nuclear optimizer existence and
compactness proofs use David Roe's `schatten_one` and `gauge_traceClass`
from #19075 (OI-B83) for the same Schatten-one gauge.
[#46215 integration](https://github.com/TauCetiProject/TauCeti/commit/d81b59c694a9155b934108465cc1c824cf458226) ·
[#14442 integration](https://github.com/TauCetiProject/TauCeti/commit/09e43a78d09cdef107d8604de0517331119edd6e) ·
[#19075 integration](https://github.com/TauCetiProject/TauCeti/commit/2fef08202e8434f6e73cc761702d91c49ff642f9)

The finite Frobenius and Hilbert–Schmidt comparison now uses
`ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius`
from independent #16010. That theorem accepts any source Hilbert basis
in finite dimension and any codomain dimension. The standard-basis
specialization in the roadmap bridge consumes it directly, and the
last local declaration in `SchattenNorm` retires with its module.
[#16010 integration](https://github.com/TauCetiProject/TauCeti/commit/0a4ee4102c6ab9af0285c16cf172b60f0dbac162)

The focused build (20,258 jobs), default build (22,812 jobs), and
Challenge with the semantic-surface audit (22,522 jobs) passed without
warnings at TauCeti `007b3a1150`. All 1,569 source-census references
resolved and all 18 available comparator signatures matched.

## November 28 compact adjoints, block unitaries, and isometric transport

The compact-operator ideal now uses `IsCompactOperator.adjoint` and
`ContinuousLinearMap.isCompactOperator_adjoint_iff` from #25726.
The two local Schauder proofs and their module retire. The native
theorems cover independently universed complete real or complex
Hilbert spaces. The integration derives the laws from accepted
compactness and adjoint-invariance results for singular values, as
prerequisites for the NoncommutativeGeometry N3 Fredholm modules.
DKPS proof descent is unverified.
[#25726 integration](https://github.com/TauCetiProject/TauCeti/commit/03915570635ec4e2f46a86642f32211bfea9a1b6)

Block-unitary membership uses Mathlib's `Unitary.map_mem` on
`ContinuousLinearMap.withLpProdMapStarAlgHom` from Forgejo #630.
Finite spectral costs and the arbitrary-dimensional transport
variation proofs keep their statements. This retires the local
membership theorem. The block algebra map was a prerequisite of
kim-em's spectral-flow additivity result. DKPS proof descent is
unverified.
[Forgejo #630 integration](https://github.com/TauCetiProject/TauCeti/commit/40822675c0a7f156b9534f0f95edf0087bed8475)

The Frobenius estimate for the projected residual uses the isometric
embedding law from Forgejo #4885, which allows infinite-dimensional
codomains. Yu–Wang–Samworth Appendix A1 uses the same embedding law
and the Frobenius adjoint law from #46201. The Theorem 3.1 real and complex
functional-calculus transport proofs use the scalar-generic conjugation
continuity theorem from chrisflav's #27674. The source census and
semantic audit now reference that native declaration. DKPS proof
descent for the integrations is unverified.
[Forgejo #4885 integration](https://github.com/TauCetiProject/TauCeti/commit/cd08f50ed292d4eae4d4d167473b4fc6060b1ef2) ·
[#46201 integration](https://github.com/TauCetiProject/TauCeti/commit/c690a1f9afa9f2f0f592d227b28af8329ec56017) ·
[#27674 integration](https://github.com/TauCetiProject/TauCeti/commit/4d7402dd106a902f4b66aea0d7a0017e6b9b188d)

The focused builds (9,683 and 8,713 jobs), default build (22,816 jobs),
and Challenge with the result semantic-surface audit (22,526 jobs)
passed without warnings at TauCeti `007b3a1150`. The Lean census probe
resolved all 1,569 references. All 18 available Davis–Kahan and
Yu–Wang–Samworth comparator signatures matched.

## November 27 Frobenius trace and spectral compression

The finite complex trace of an adjoint square now uses
`TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_eq_re_trace` from
#46201 and `LinearMap.norm_toContinuousLinearMap_le_frobenius` from
Forgejo #4885. The native laws give positivity and faithfulness
without choosing a basis. The DKPS statements on continuous linear
maps keep their scope. #46201 derives the equality from the existing
basis trace formula for the ShortGRH spreading-map development.
Forgejo #4885 derives the comparison from the Schatten bound at
`p = 2` for QuasiregularMaps §1.4. DKPS proof descent is unverified.
[#46201 integration](https://github.com/TauCetiProject/TauCeti/commit/c690a1f9afa9f2f0f592d227b28af8329ec56017) ·
[Forgejo #4885 integration](https://github.com/TauCetiProject/TauCeti/commit/cd08f50ed292d4eae4d4d167473b4fc6060b1ef2)

The principal-sine trace uses a finite compression identity proved
by applying `ContinuousLinearMap.comp_cfc_eq_cfc_comp` to the
projector and its complement. The symbol can still be any complex
function that vanishes at zero, because continuity is needed only
on the finite spectra. This retires the local joint-eigenbasis
calculation. The accepted SA-D34 prerequisite from #16184 follows
Jireh Loreaux's Mathlib `Commute.cfcHom` proof.
[#16184 integration](https://github.com/TauCetiProject/TauCeti/commit/78d22ee9e5dad58dbb36f72e7d9fb817c3aa2629)

The focused build (8,827 jobs), default build (22,816 jobs), and
Challenge with the result semantic-surface audit (22,526 jobs)
passed without warnings at TauCeti `007b3a1150`. All 1,569
source-census references resolved and all 17 available comparator
signatures matched.

## November 27 block functional calculus

The finite self-adjoint block formula now uses
`ContinuousLinearMap.cfc_withLpProdMap` from kim-em's HeegaardFloer
spectral-flow additivity PR on Forgejo #630. The finite and bounded
calculi agree on each block and on their sum. The union of the two
finite spectra makes every real symbol continuous on the set used
by the native theorem. The sharpness angle, tangent, and double-angle
formulas keep their original statements. The local inclusions and
intertwining proof retire. DKPS proof descent is unverified.
[Forgejo #630](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/630) ·
[Integration](https://github.com/TauCetiProject/TauCeti/commit/40822675c0a7f156b9534f0f95edf0087bed8475)

The focused build (8,683 jobs), default build (22,816 jobs), and
Challenge with the result semantic-surface audit (22,526 jobs)
passed without warnings at TauCeti `007b3a1150`. All 1,569
source-census references resolved and all 17 available comparator
signatures matched.

## November 27 product projections and block singular-value sums

The projector onto a product subspace now uses
`WithLp.starProjection_comap_prod`, contributed by tauceti-ai-for-science
as a supporting result for the TaubesGromov §7.20 Sobolev trace PR on
Forgejo #7619. The native proof requires orthogonal projections of the
two factors. DKPS retains the bundled linear-map equality for the
direct-rotation and trace assemblers and retires its two forwarding
theorems. The integration records reuse of the product-subspace
expression from `ZLattice.orthSum`. DKPS proof descent is unverified.
[Forgejo #7619](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/7619) ·
[Integration](https://github.com/TauCetiProject/TauCeti/commit/e05f2514af29ec24ff98757802a0a9ac9facf4dd)

The finite block Schatten and trace-norm identities now use
`LinearMap.ncard_ofPred_singularValues_prodMap_withLpMap` from #14456
(Majorization B4), in its #35650 form. The nonzero multiplicities
identify the finite multiset away from zero. Source dimension adds
across the blocks, which recovers the zero multiplicities and allows
arbitrary penalties with a value at zero. This retires the local
polar-decomposition and eigenbasis calculation. #14456 reports that
no external formalization was vendored.
[#14456 integration](https://github.com/TauCetiProject/TauCeti/commit/13f061f3f1b1dfce3a28c5af2629c16b08b97584) ·
[#35650 integration](https://github.com/TauCetiProject/TauCeti/commit/5eeeaf3f759c9cea1e90419989d43b7c6150f16e)

The focused build (8,929 jobs), default build (22,816 jobs), and
Challenge with the result semantic-surface audit (22,526 jobs)
passed without warnings at TauCeti `007b3a1150`. All 1,570
source-census references resolved and all 17 available comparator
signatures matched.

## November 27 finite nuclear trace support and equality

The unitary trace support bound uses chrisflav's #43341 contraction
trace inequality with the inverse isometry as the trace-pairing map.
This retires the standalone proof of the absolute trace bound. The
operator-norm estimate includes the zero-dimensional space. #43341
landed under MathematicalStatisticsHighDimensional §1.4.
[#43341 integration](https://github.com/TauCetiProject/TauCeti/commit/b01b009b08f6340c9d6d0c383eb0095ce2b4f9ba)

The finite equality `re tr A = ‖A‖₁` now uses the maximizer criterion
from jizhi-de-jichi's SpectralSteepestDescent §1.2 integration #46215.
The identity contraction specializes the factorization criterion to
`|A| = A`. Native positivity and uniqueness of the modulus give the
equivalence with `A.IsPositive`, including a nontrivial kernel. The
real and complex optimizer arguments retain their original statements.
DKPS proof descent for #43341 and #46215 is unverified.
[#46215 integration](https://github.com/TauCetiProject/TauCeti/commit/d81b59c694a9155b934108465cc1c824cf458226)

The focused build (9,689 jobs), default build (22,814 jobs), and
Challenge with the result semantic-surface audit (22,524 jobs)
passed without warnings at TauCeti `007b3a1150`. All 1,572
source-census references resolved and all 17 available comparator
signatures matched.

## November 27 projector trace-norm and modulus trace

The projector-difference modulus now splits through
`Submodule.sinAngleOperator_mul_starProjection` from David Roe's #17050
integration (PA-B10/B11). Applying the same theorem to the complements
identifies the second block as the modulus of the adjoint of the reverse
sine. Our #20358 (PD-A47) converts the bounded moduli to finite moduli.
The trace-norm formula still covers unequal subspace dimensions and
right angles. #17050 reports no external formalization was vendored.
[#17050 integration](https://github.com/TauCetiProject/TauCeti/commit/e36963f4148ed374ed24fcac1fe1953e93b69982) ·
[#20358 integration](https://github.com/TauCetiProject/TauCeti/commit/f4a3266bdf016c565840d069c5db06eb5352ddd1)

In the finite basis formula, `LinearMap.re_trace_operatorAbs` replaces
the separate Gram-eigenbasis proof of the modulus trace. This API came
from jizhi-de-jichi's SpectralSteepestDescent #46215 and also serves
DKPS's aligned-basis and block-trace arguments. Its integration records
reuse of an existing TauCeti calculation. DKPS proof descent is
unverified. The positive Ky Fan trace proof uses
`LinearMap.IsPositive.eq_operatorAbs` from #16450 directly. #16450
explicitly reports independent development and credits the DKPS roadmap.
[#46215 integration](https://github.com/TauCetiProject/TauCeti/commit/d81b59c694a9155b934108465cc1c824cf458226) ·
[#16450 integration](https://github.com/TauCetiProject/TauCeti/commit/7d1da9ada3041f5e1e5d10884964da59fc89e5b9)

The focused build (9,179 jobs), default build (22,810 jobs), and
Challenge with the result semantic-surface audit (22,520 jobs)
passed without warnings at TauCeti `007b3a1150`. All 1,572
source-census references resolved and all 17 available comparator
signatures matched.

## November 27 native principal-angle embedding and basis energy

The finite cosine energy formula uses #16661's
`Submodule.principalCosines_range_eq_singularValues` on the source
subspace inclusion. This retires the local domain-compression
singular-value proof and its cosine and sine consequences. #16661
reports independent development and acknowledges the DKPS roadmap
implementation of the trial-map angle API for SSP-C01–C08.
[#16661 integration](https://github.com/TauCetiProject/TauCeti/commit/c5920d8f1e7cad46b0c0d79052124180557ea6d2)

The full trace formula and both cosine–sine frame proofs now use
`Submodule.singularValues_sinThetaEmbedding` from our #19329
submission (SSP-C28/C29). The frame existence proof keeps its
complement-valued singular vectors through the native isometric
inclusion law. #19329 assembled accepted TauCeti and Mathlib APIs
into the directed tangent construction. The local DKPS frame
theorems remain distinct results.
[#19329 integration](https://github.com/TauCetiProject/TauCeti/commit/3c5f90168962d9621de78324b9bbf1ce3fe3f383)

The real and complex Proposition 4.2 basis-energy proofs read the
squared principal sines through `Submodule.sq_sinThetaFrobenius` from
our DKPS-derived #18985 (SSP-D02) and the orthonormal-family identity
from our DKPS-derived #20342 (canonical SSP-D16). Mathlib's Pythagoras
converts the complement energy to the printed deficit formula.
[#18985 integration](https://github.com/TauCetiProject/TauCeti/commit/8f3309548f652e2dcad9f36c5642a1e5f4b0d2a0) ·
[#20342 integration](https://github.com/TauCetiProject/TauCeti/commit/93100a5ab2aab79794c6da85a98e8747aaa29591)

The focused build (9,967 jobs), default build (22,804 jobs), and
Challenge with the result semantic-surface audit (22,514 jobs)
passed without warnings at TauCeti `007b3a1150`. All 1,572
source-census references resolved and all 17 available comparator
signatures matched.

## November 27 rectangular sine blocks and compressions

The norm of the rectangular sine block now follows from
`Submodule.norm_starProjection_orthogonal_comp`, using the isometric
inclusion of the source subspace and preservation of the operator norm
under codomain restriction. The bounded residual estimates and
Section 8's `norm_sineBlockC_eq_directedProjectionGap` share this
argument. The general norm identity still applies in incomplete
ambient spaces. #16661 reports independent development and acknowledges
the DKPS roadmap implementation.
[#16661 integration](https://github.com/TauCetiProject/TauCeti/commit/c5920d8f1e7cad46b0c0d79052124180557ea6d2)

The rectangular compression bound is now the zeroth case of
`ContinuousLinearMap.singularValue_orthogonalProjectionOnto_comp_comp_subtypeL_le`.
#24866 generalizes the range-compression lemma introduced with the
Hilbert–Schmidt energy theorem in #16622. Both were submitted by
tauceti-ai-for-science. Mathlib's operator-norm laws now supply the
codomain-restriction norm equality and the single-projection
contraction used by the residual proof.
[#16622 integration](https://github.com/TauCetiProject/TauCeti/commit/cbeaee9f03627f5c09da950d62a5cf7af049e10d) ·
[#24866 integration](https://github.com/TauCetiProject/TauCeti/commit/09317e21889746f91b731fece5a5faad9a48b374)

The reflected sine corner uses the native isometric invariance from
our DKPS-derived #13866 directly on the complete singular-value
sequence. The local contractive right-inverse theorem still covers
split surjections that can have a kernel. The ambient extension of
a rectangular subspace block also stays available at its
isometric-inclusion scope.
[#13866 integration](https://github.com/TauCetiProject/TauCeti/commit/7bbe813acf610ee6db4caba078b9c4facf357b90)

The focused build (9,899 jobs), default build (22,804 jobs), and
Challenge with the Section 8 and result semantic-surface audits
(22,516 jobs) passed without warnings at TauCeti `007b3a1150`.
All 1,572 source-census declaration references resolved and all 17
available comparator signatures matched.

## November 27 complementary projections and directed gaps

Mathlib's `Submodule.starProjection_orthogonal_val` replaces
`Submodule.starProjection_orthogonal_apply` at every maintained call site.
`Submodule.norm_sq_eq_add_norm_sq_starProjection` replaces both local
`norm_sq_eq_starProjection_add_orthogonal` proofs in the cosine and Halmos
developments. The direct-rotation intertwiner uses
`Submodule.starProjection_orthogonal'` twice in place of its double-complement
projection theorem. These projection formulas apply over any `RCLike` field
and require an orthogonal projection, including in incomplete ambient spaces.
[Pinned Mathlib projection API](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean)

#14109's `Submodule.projectionGap_orthogonal` and
`Submodule.directedProjectionGap_orthogonal` replace the symmetric and
directed complement-gap proofs. The symmetric gap is unchanged and the
directed gap reverses orientation. Section 8 keeps its source-facing
statements. The crossed-intersection proof uses
`directedProjectionGap_le_iff` from #15983 for its two pointwise estimates,
and `disjoint_orthogonal_of_directedProjectionGap_lt_one` from #16645 for
the nonzero-defect case. The reverse estimate from a single vanishing
crossed intersection still covers infinite-dimensional Hilbert spaces.
All three integrations were submitted by tauceti-ai-for-science.
Proof descent for these APIs is unverified.
[#14109 integration](https://github.com/TauCetiProject/TauCeti/commit/b4b0f0f893f5b923b56607eb81d4b293c3696d30) ·
[#15983 integration](https://github.com/TauCetiProject/TauCeti/commit/0b158be1c6578d63da36f4a1e8c585b3556e63e8) ·
[#16645 integration](https://github.com/TauCetiProject/TauCeti/commit/3b449bc8628f565cf81e0129f4bd235e041d9f08)

The extraction manifest preserves the retired DKPS names and source
anchors. The DKPS projection-block and crossed-gap donors credit Jon Crall
and GPT 5.6 High, with Kitware 2026 copyright under Apache-2.0. The
paper-adjacent proofs retain their module credits for Jon Crall, Claude
Fable 5, Claude Opus 5, OpenAI GPT-5.6 Thinking, and OpenAI GPT-5.6 Sol.

The focused build (10,557 jobs), full default build (22,804 jobs), and
Challenge with the Section 3, Section 8, and result semantic-surface
audits (22,518 jobs) passed without warnings at TauCeti `007b3a1150`.
All 1,572 source-census declaration references resolved and all 17
available comparator signatures matched.

## November 27 native subspace reflections

The local `Submodule.reflectionOperator` definition is retired. The
reflection in each construction is Mathlib's `Submodule.reflection`.
Composition, operator norms, and the bounded operator algebra use its
continuous-linear-map coercion. This preserves the original scalar-generic
scope, including orthogonally complemented subspaces of incomplete spaces.
The isometric equivalence and involution are the Mathlib coverage for
PA-C03 and PA-C04.
[Mathlib reflection](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Analysis/InnerProductSpace/Projection/Reflection.lean)

TauCeti #14109 by tauceti-ai-for-science supplied the operator formula
`Submodule.coe_reflection` and `Submodule.commute_reflection_iff` for
PA-C05 in the PA-C01–C12 block and gap contribution. Reducing-subspace
callers combine the latter with the accepted projection commutator.
Proof descent from the early DKPS donor to #14109 is unverified. Our
accepted SSP-C31 submission #27804 supplied
`Submodule.reflection_mul_self`, `Submodule.isSelfAdjoint_reflection`,
and `Submodule.reflection_mem_unitary`. These replace the separate
involution, adjoint, and unitary proofs used by the bounded and unbounded
double-angle arguments.
[#14109 integration](https://github.com/TauCetiProject/TauCeti/commit/b4b0f0f893f5b923b56607eb81d4b293c3696d30) ·
[#27804 integration](https://github.com/TauCetiProject/TauCeti/commit/993a5a824395596d7c3d4e178aa62a8a8e82c167)

Mathlib's operator norm invariance under isometries replaces the two
reflection-specific norm proofs. Proposition 6.1 and the reflected
defect doubling proof use the isometric singular-value invariance
from our DKPS-derived #13866. This is the isometric-invariance
prerequisite for OI-B72. It also covers the incomplete ambient space
of Proposition 6.1.
[#13866 integration](https://github.com/TauCetiProject/TauCeti/commit/7bbe813acf610ee6db4caba078b9c4facf357b90)

The historical local declaration names are recorded in the extraction
manifest. The projection-block donor is anchored at `df036cd` and its
pre-retirement form at `b7e6479a5`, with credit to Jon Crall and GPT 5.6
High, Kitware 2026, Apache-2.0. The block numerical-range argument,
scalar transport, and domain-aware spectral reflection statements
use the native representation. The pointwise scalar multiplication
formula and the pointwise involution on the bounded operator coercion
remain for proofs that rewrite in those forms.

The focused build (10,519 jobs), full default build (22,804 jobs), and
Challenge with the Section 3 and result semantic-surface audits
(22,516 jobs) passed without warnings at TauCeti `007b3a1150`.
All 1,572 source-census declaration references resolved. All 17 available
comparator signatures matched.

## November 27 bounded trial residuals on the Sylvester operator

The bounded invariant-pair residual and the general bounded trial residual
now use `ContinuousLinearMap.sylvester A M X` directly. The Section 1
declaration `Equation1_8` keeps its printed argument order, and the
Section 8 estimates keep their real and complex scopes. The native
Sylvester application gives the same formula without completeness or
isometry assumptions. #14951 introduced the operator for SSP-B01 and
reports independent development with no vendored formalization.
[#14951 integration](https://github.com/TauCetiProject/TauCeti/commit/6ea8c5318607c3697111955208764e9146ce0a52)

The exact-range cross-block proof now uses the two native Rayleigh–Ritz
projection identities from #16661. The redundant projection wrapper
retires. The Section 1 block-column identity still applies to invariant
orthogonally complemented subspaces in incomplete ambient spaces. The
bounded donor declarations before retirement are anchored at
`035e85d0f` in `BoundedOperator/Problem.lean`,
`SinTheta/Bounded/Core.lean`, and `BoundedOperator/TrialResidual.lean`.
The headers credit Jon Crall with GPT 5.6 High or OpenAI GPT-5.6 Thinking
under Apache-2.0, Kitware 2026.
[#16661 integration](https://github.com/TauCetiProject/TauCeti/commit/c5920d8f1e7cad46b0c0d79052124180557ea6d2)

The directed residual equation now uses
`Submodule.IsReducing.sylvester_starProjection_orthogonal_comp`. #36835
generalized the earlier DKPS-credited result from symmetric operators to
reducing subspaces. DKPS still expresses the equation in the restricted
codomain needed by its Sylvester estimates.
[#36835](https://github.com/TauCetiProject/TauCeti/pull/36835)

The focused build (10,325 jobs), full default build (22,804 jobs), and
Challenge with the Section 8 and semantic-surface audits (22,516 jobs)
passed without warnings. A Lean probe checked the original Equation
(1.8) formula at its full scope. The source census resolved all 1,572
registered declarations.

## November 27 Ritz residuals and finite tangent bounds

DKPS now uses the accepted SSP-C28/C29 tangent estimate from its own
#26822. For a trial isometry `X`, its range equivalence transports the
Ritz compression bound, the residual, and the unitarily invariant
seminorm to the canonical range-subspace formulation. Equality of
singular values recovers the conclusion for any tangent representative.
Specializing to the native Ky Fan seminorm gives every prefix bound.
The paper's interval and rank hypotheses are preserved, as is the
right-angle exclusion. The local singular-vector witness and prefix
proofs retire. Their source at `161446e6b` is in
`DavisKahan/FiniteDimensional/TanTheta/RitzResidual.lean`, by Jon Crall
and GPT 5.6 High, Kitware 2026, Apache-2.0.
[#26822](https://github.com/TauCetiProject/TauCeti/pull/26822) ·
[Accepted integration](https://github.com/TauCetiProject/TauCeti/commit/3dd25fa2147bc1998858ca867f2c2b3381c58d26)

The independently developed #16661 supplies the Rayleigh–Ritz Frobenius
decomposition and minimality, and the principal sine and cosine
identifications for isometric trial maps. Its integration acknowledges
DKPS's roadmap implementation. The local Frobenius proofs, range
projection proof, and sine and cosine dictionary retire. Local callers
take the actual trial-map range and use the accepted singular-value
formulas. Mathlib supplies the symmetry of the adjoint compression and
the left inverse of a linear isometry. The remaining linear-map Ritz
formulas and invariant-pair covariance continue to support the
paper-facing interfaces. The source anchor for the retired trial-map
helpers is `161446e6b:ForTauCeti/Analysis/InnerProductSpace/Residual/`.
[#16661 integration](https://github.com/TauCetiProject/TauCeti/commit/c5920d8f1e7cad46b0c0d79052124180557ea6d2)

The backport removes 602 net lines of Lean. The focused build (9,827 jobs),
full default build (22,804 jobs), and Challenge with the Theorem 6.3 and
semantic-surface audits (22,516 jobs) passed without warnings. A Lean
probe recovered both retired Frobenius statements at their original
linear-map scope. The source-census probe resolved all 1,573 declarations.

## November 27 characteristic roots, polar laws, and orthogonal projections

DKPS pins TauCeti at `007b3a1150fc0293b327e10238b5e097afc05c56` with the
same Mathlib and Lean. The normal displacement-cost proof now obtains the
characteristic-root multiset from `Module.Basis.roots_charpoly_of_apply`.
Bastiaan Braams’s #45937 supplies it as part of
EigenvalueAndSingularValueInequalities §3.5. The PR describes the root lemma
as new work and credits lean-CKMA separately for the first Hoffman–Wielandt
bound and its Frobenius expansion. DKPS retains the arbitrary penalty
identity and the real scalar-extension argument. The replaced proof block
is in `NormalCharpolyCost.lean` at `345e511bf` (Jon Crall and GPT-6,
Kitware 2026, Apache-2.0).
[#45937](https://github.com/TauCetiProject/TauCeti/pull/45937)

The nuclear transport dual now uses the rectangular
`ContinuousLinearMap.polarFactor_conj` from MorseTheory M2 #33543 and
the unitary commutation law from chrisflav’s VonNeumannAlgebras Layer 2
#41452. The regular-block projection identities also use #41452’s
initial and final projection laws. The two general-purpose DKPS theorems
in `Polar/Symmetry.lean` at `345e511bf` retire (Jon Crall and GPT-6,
Kitware 2026, Apache-2.0). Kernel completion and the geometric
identification of the regular block remain DKPS proofs.
[#33543 integration](https://github.com/TauCetiProject/TauCeti/commit/7e361e004a9036cf8d369f62322e8ffa1163c13a) ·
[#41452 integration](https://github.com/TauCetiProject/TauCeti/commit/72bd47d10f6d4e1718f4081ce1f96ce87fba6ba1)

The odd-modulus splitting and nuclear root profile now use #33543’s
`ContinuousLinearMap.modulus_conj`. Halmos reconstruction still uses
the DKPS conjugation theorem for source Gram operators with unrelated
target spaces. Proof descent from DKPS is unestablished for these
native modulus and polar laws.
[#33543 integration](https://github.com/TauCetiProject/TauCeti/commit/7e361e004a9036cf8d369f62322e8ffa1163c13a)

Halmos decomposition and nonacute rotation now take their orthogonal
projection instances for intersections and orthogonal sums from #42554
and #42936. The native sum law has the original incomplete-space scope.
The range projection of an isometric trial map and its formula
`X ∘L X.adjoint` now use TauCeti’s `RangeProjection` API. The underlying
formula came from #16661, which explicitly describes independent work and
acknowledges DKPS’s implementation of the OperatorTheory roadmap. #42936
generalizes the projection facts as support for semiparametric score
spaces. The eight DKPS isometric range and adjoint helpers retire with
their module. The original trial-residual and reflection-defect
statements continue to use the same norm-preserving hypothesis.
[#42554 integration](https://github.com/TauCetiProject/TauCeti/commit/e0b62e5d1606cdbb679a55b09af8cb306edf2def) ·
[#42936 integration](https://github.com/TauCetiProject/TauCeti/commit/b7158a7a74a5e16704f49fc52aef1adb7b39071d) ·
[#16661 integration](https://github.com/TauCetiProject/TauCeti/commit/c5920d8f1e7cad46b0c0d79052124180557ea6d2)

The backport removes 222 net lines of Lean. The focused build (10,019 jobs),
full default build (22,804 jobs), and Challenge with the Section 3 and
semantic-surface audits (22,512 jobs) passed without warnings. The import
policy reported zero violations.

## November 27 closed sesquilinear forms in the free-beam realization

The coercive form represented by the bounded operator now uses
`InnerProductSpace.formSolutionMap` and `formSolutionOperator`. Its unbounded
realization is `ContinuousLinearMap.closedFormOperator`, with self-adjointness
from the first representation theorem at shift zero. These are the form
representation portion of UO-D06 from chrisflav’s #41886. The original
bounded data determines the same sesquilinear form, and the free-beam
arguments in both scalar fields share the same solution-operator formula.
[#41886](https://github.com/TauCetiProject/TauCeti/pull/41886)

The graph of the represented operator agrees with the partial inverse
of the ambient solution operator. This equality needs no ambient completeness
and connects the closed-form construction to the compact-inverse spectrum
and graph compactness proofs. The original domain, action, and form energy
continue to give the Section 9 statements. The separate local bounded form
inverse, its composition formula, and the unused symmetry and energy
wrappers retire.
[#37946](https://github.com/TauCetiProject/TauCeti/pull/37946)

The source notices are anchored at `c727b53fe` in
`DavisKahan/SpectralTheory/FormMethod/CoerciveFormResolvent.lean`. #41886
credits the DKPS adaptation in `SelfAdjointMaximal`. The form realization
and Lax–Milgram solution machinery have unestablished DKPS descent.

The focused build (9,581 jobs), default build (22,794 jobs), and Challenge
with the Section 9 and semantic-surface audits (22,502 jobs) passed without
warnings. All 17 available comparator signatures matched. A separate Lean
check recovered the original bounded-inverse expression for the solution
operator over `RCLike`. The import policy reported zero violations.

## November 27 bounded inverses in the free-beam realization

The coercive-form operator is now `LinearPMap.inverse` on the range of
the variational resolvent. The domain and inverse laws, and self-adjointness
of the inverse of an injective bounded self-adjoint map, come from #37946.
The real and complex beam proofs use these laws for affine modes, resolvent
eigenvectors, and the classical graph. The local nonnegativity theorem now
uses the native inverse and applies without ambient completeness or a
self-adjointness hypothesis on the bounded map.
[#37946](https://github.com/TauCetiProject/TauCeti/pull/37946)

The separate one-plus self-adjointness proof retires. #41886 provides
`LinearPMap.IsFormalAdjoint.isSelfAdjoint_of_surjective_add_smul` at every
real shift and without a nonnegative form bound. The local density lemma
still applies to nonnegative operators without formal self-adjointness.
The historical density and maximality arguments credit Adam Bornemann's
Spectra proofs at `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`.
#41886 separately credits DKPS for its `SelfAdjointMaximal` dependency.
The extraction manifest preserves the source notices and distinguishes
that dependency from the accepted real-shift proof.
[#41886](https://github.com/TauCetiProject/TauCeti/pull/41886)

The form data uses `adjoint_injective_iff_denseRange` for its dense
embedding. The local adjoint injectivity field and free-beam proofs retire.
The form embedding and variational resolvent use Mathlib's
`IsCompactOperator`. TauCeti #32253 supplies the subsequence and
totally bounded image criteria used to prove equivalence with the retained
paper condition on graph-bounded sequences. The reverse implication adapts
the separated-sequence argument in Mathlib's `IsSeqCompact.totallyBounded`.
[Forgejo #2801](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2801) ·
[#32253](https://github.com/TauCetiProject/TauCeti/pull/32253)

The focused build (9,575 jobs), full default build (22,792 jobs), and
Challenge with the Section 9 and semantic-surface audits (22,500 jobs)
passed without warnings. All 17 available comparator signatures matched,
and all 1,573 source-census references resolved. The import policy reported
zero violations, and the declaration-name findings stayed the same. The
backport removes 569 net lines of Lean.

## November 27 real resolvents and the free-beam spectrum

DKPS retired the residual `realResolventSet` predicate and its sign-conversion
bridges. The accepted `LinearPMap.resolventSet` and `IsResolventAt` from
harahu's #12771 use the shift `z I - A` (SA-D01/D02). For reducing blocks,
`isResolventAt_iff_surjective_and_apply_smul_sub` from #15996 combines
surjectivity and the bounded left inverse. Unitary transport now works at
every scalar. Real complexification and change of scalar model keep their
incomplete-space scope. Both complexification paths share the inverse proof
in `ForTauCeti`. These transport and block arguments remain local.
[#12771](https://github.com/TauCetiProject/TauCeti/pull/12771) ·
[#15996](https://github.com/TauCetiProject/TauCeti/pull/15996)

The bounded restriction bridge applies `ContinuousLinearMap.spectrum_toPMap_top`
as generalized by harahu in #21704. The eigenvector introduction rule uses
`LinearPMap.eq_zero_of_apply_eq_smul` from #27591. The real and complex
free-beam proofs use the scalar-shift law from #14459 and the compact inverse
spectrum calculation from #37946, which introduced the latter while
formalizing the Dirichlet operator. The free-beam result keeps its exact
eigenvector and spectral parameter. No DKPS proof descent is established for
these accepted declarations.
[#21704](https://github.com/TauCetiProject/TauCeti/pull/21704) ·
[#27591](https://github.com/TauCetiProject/TauCeti/pull/27591) ·
[#14459](https://github.com/TauCetiProject/TauCeti/pull/14459) ·
[#37946](https://github.com/TauCetiProject/TauCeti/pull/37946)

The extraction manifest records the retired declarations and their source
notices at `1c258a1966b47c5006b2d8256a942d72ce64ad26`. The previous
October sign-convention equivalence remains in the historical proof-lineage
record.

The focused build (9,759 jobs), full default build (22,790 jobs), and combined
Challenge and paper audits (22,498 jobs) passed without warnings. All 17
available comparator signatures matched, and all 1,573 source-census
declaration references resolved. The import policy reported zero violations,
and the declaration-name findings were unchanged from the previous checkout.
The backport removes 455 net lines of Lean.

## November 27 bounded perturbations of partial maps

DKPS now writes an ambient bounded perturbation as `V.toLinearMap +ᵥ A`,
using Mathlib's action on partial maps. The domain is definitionally
`A.domain` and the pointwise sum agrees with the former `addBounded`
definition by commutativity. The paper's role-reversal proof uses
`neg_vadd_vadd`. Bounded Kato–Rellich is the accepted
`LinearPMap.isSelfAdjoint_perturb_bounded` from #13871 (SA-C54), with
Mathlib's symmetry-to-self-adjointness equivalence at the existing
symmetric-operator hypotheses.
[#13871](https://github.com/TauCetiProject/TauCeti/pull/13871)

The accepted proof came through the DKPS port with Spectra provenance.
The original DKPS declarations are recorded at `887f5daae9edaad6d5e22186241930a2f1d2cffc`
in `ForTauCeti/Analysis/InnerProductSpace/LinearPMap/Closed.lean` and
`DavisKahan/SinTheta/BoundedPerturbation.lean` (Jon Crall and OpenAI
GPT-5.6 Thinking, Kitware 2026, Apache-2.0). The Part III presentation
and its source evidence retain the real and complex Hilbert-space scope.

The continuation proof uses Mathlib's `add_vadd` and `zero_vadd` in place
of its local composition and zero lemmas. Their original statements are in
`DavisKahan/Sources/DavisKahan1970/Section8/Theorem82UnboundedPath.lean`
and `DavisKahan/SpectralTheory/UnboundedBandLipschitz.lean` at the same revision.

The focused build (12,233 jobs), default build (22,788 jobs), and combined
Challenge and paper audit build (22,498 jobs) passed without warnings. All
17 available comparator signatures matched, and the source census resolved
all 1,573 declaration references against `DavisKahan.All`. The local name
scanner flags `neg_vadd_vadd` and `LinearPMap.vadd_domain` as new findings.
Lean resolves both imported names in the paper's semantic-surface audit.

## November 27 partial-map conjugation and closed graphs

The Riccati graph rotation and the real and complex paper arguments use
`LinearPMap.conj` directly. The inverse equivalence supplies the pullback.
Native domain, action, self-adjointness and resolvent laws retire the local
pullback and unitary-conjugation implementations. Mathlib supplies
`LinearIsometryEquiv.submoduleMap` for the conjugating isometry on a
spectral range. The Riccati reduction still gives explicit two-way
intertwining. The local unitary-conjugation source carries Spectra
ancestry. The generic conjugation in Forgejo #1606 is the independent
SA-C20–C24 integration by tauceti-ai-for-science. The earlier DKPS-derived
#13871 supplies the original SA-C25–C28 integration.
[Forgejo #1606](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1606) ·
[#13871](https://github.com/TauCetiProject/TauCeti/pull/13871)

The graph-core residual proof applies `LinearPMap.IsClosed.mem_domain_of_tendsto`
from #13871. Harahu simplified its proof in #36956. The paper argument
still accepts graph-dense trial data for a possibly nonclosed trial
operator. The closed-graph limit applies to the ambient operator.
[#36956](https://github.com/TauCetiProject/TauCeti/pull/36956)

The unused domain-defined `RelativelyBounded` predicate and its seven
laws retire. The native SA-C44–C51 API in #16432 allows the perturbation
to be defined on a larger domain. Harahu generalized it to semilinear
maps in #36206, and #43512 moved it to `Relative/Bound`. The #16432 PR
reports no vendored code.
[#16432](https://github.com/TauCetiProject/TauCeti/pull/16432) ·
[#36206](https://github.com/TauCetiProject/TauCeti/pull/36206) ·
[#43512](https://github.com/TauCetiProject/TauCeti/pull/43512)

The extraction manifest records the removed declarations at
`77b4e837e3a828aabf4e2f0b9c9d30de08e574a6` (Jon Crall and OpenAI GPT-5.6
Thinking, Kitware 2026, Apache-2.0).

The focused build (12,724 jobs), default build (22,788 jobs), and combined
Challenge and semantic-surface build (22,494 jobs) passed without warnings.
All 17 available comparator signatures matched. The import policy reported
zero violations, and the name-drift check kept the 49 baseline findings.
The backport removes 531 net lines of Lean.

## November 27 angular graphs and the exact graph gap

TauCeti #16152 covers SSP-C11 through SSP-C14. Its integration
`01b57bf91e9f91a7aa114647a3e3a7ece5f8b0e0` is by tauceti-ai-for-science.
The PR reports independent formalization and credits the DKPS roadmap.
[#16152](https://github.com/TauCetiProject/TauCeti/pull/16152)

The Riccati and angle proofs use `Submodule.IsAngularOperator`,
`Submodule.graphSubspace`, and the native membership, projection, and gap
theorems. For the angular operators in these proofs, the native graph
image agrees with the previous closed range. Where a projection is
needed, completeness of the base gives completeness of the native graph.
The acute-to-graph construction, its uniqueness and angle consequences,
and the comparison with rectangular and partial-map graphs remain here.
The range comparison works for arbitrary bounded operators without
ambient completeness.

The declarations and their source notices before retirement are recorded
at `37bf630caae3b61fec4a344c4b307a621a2c9d56` in
`DavisKahan/SpectralTheory/GraphSubspace.lean`, `OperatorAngle.lean`,
and `DavisKahan/InfiniteDimensional/SinTheta/Continuation/WitnessRiccati.lean`
(Jon Crall and GPT 5.6 High for the graph proofs, Jon Crall and OpenAI
GPT-5.6 Thinking for the angular predicate and Riccati coordinate proof,
Kitware 2026, Apache-2.0).

The focused build (10,005 jobs), default build (22,788 jobs), and combined
Challenge and paper semantic-surface build (22,494 jobs) passed without
warnings. All 17 available comparator signatures matched. The 49 baseline
name-drift findings stayed the same. The backport removes 666 net lines of
Lean.

## November 27 Lyapunov positivity and positive-operator estimates

The unbounded quarter-angle positivity proof uses
`ContinuousLinearMap.le_re_of_mem_spectrum_of_positive_lyapunov` at a
zero lower form bound. This replaces the separate square-root similarity,
spectrum-transport and dissipativity proofs in
`ForTauCeti/Analysis/InnerProductSpace/LyapunovPositivity.lean`. The
unbounded application uses injectivity of its positive weight. Its
spectral compression produces the positive invertible operator used in
the native theorem. The local proof originated at
`ca250f447167afea1042702f45b070747d6dc91b` (Jon Crall and Claude Opus 5,
Kitware 2026, Apache-2.0). The native half-plane estimate came from
Jon Crall's bounded SSP-C31 port #27804. Native coercive invertibility
comes from #26821.
[#27804](https://github.com/TauCetiProject/TauCeti/pull/27804) ·
[#26821](https://github.com/TauCetiProject/TauCeti/pull/26821)

The graph and Part III proofs use the Hilbert-space positivity and
invertibility theorem from tauceti-ai-for-science's independently
formalized #16152. Its inverse theorem supports real and complex scalars.
The direct-rotation and inverse-defect proofs use the positive-operator
bound from the same contributor's #42554, including the incomplete
ambient scope of the original Cauchy–Schwarz statement. The Lyapunov proof
uses the zero-form kernel theorem from their Morse–Bott #38017. The latter
two integrations give no DKPS proof attribution. The retired coercivity
helpers are recorded at `cdb920532` (Jon Crall and Claude Fable 5,
Kitware 2026, Apache-2.0).
[#16152](https://github.com/TauCetiProject/TauCeti/pull/16152) ·
[#42554](https://github.com/TauCetiProject/TauCeti/pull/42554) ·
[#38017](https://github.com/TauCetiProject/TauCeti/pull/38017)

The focused build (9957 jobs), full default build (22786 jobs), and
combined Challenge and paper semantic-surface build (22492 jobs) passed
without warnings. All 17 available Davis–Kahan comparator signatures
matched. The name-drift check kept the 49 baseline findings. The change
removes 250 net lines of Lean.

## November 27 Gram spectral measure and projection laws

The Gram rank and band estimates and their paper callers use
`LinearPMap.spectralPVM` directly on `gramLinearPMap X`. The local
`gramSpectralPVM` definition and its definitional projection equality
retire. The rank estimates retain the strict thresholds and their scope
over rectangular maps between complete complex Hilbert spaces. The
retired Gram declarations are recorded at
`b081f639933cd952c8a5d8a710c2afd92a6ccb76` (Jon Crall and OpenAI GPT-5.6
Thinking, Kitware 2026, Apache-2.0). The native partial-map PVM comes
from roed-math's separate SA-E01 construction. The local Gram rank and
spectral selection arguments are DKPS work.
[#41596](https://github.com/TauCetiProject/TauCeti/pull/41596)

The Rayleigh–Ritz, spectral cutoff, FreeBeam and Sylvester proofs use
the native intersection, nested-set, idempotence, and null-set laws.
The abstract projection laws come from Jon Crall's DKPS/Spectra port
#17527. The pointwise idempotence and null-set monotonicity come from
his #19145 and #19005, which use that core. The Sylvester grid uses
the arbitrary-countable squared-norm splitting from the DKPS-derived
#18895. The retired grid and cutoff wrappers are recorded in DKPS at
`0efd21085` (Jon Crall and Claude Opus 5, Kitware 2026, Apache-2.0).
The statement that a nonzero spectral block meets the spectrum stays
in DKPS as a consequence of native spectral support.
[#17527](https://github.com/TauCetiProject/TauCeti/pull/17527) ·
[#19145](https://github.com/TauCetiProject/TauCeti/pull/19145) ·
[#19005](https://github.com/TauCetiProject/TauCeti/pull/19005) ·
[#18895](https://github.com/TauCetiProject/TauCeti/pull/18895)

The focused build including FreeBeam (10347 jobs), full default build
(22786 jobs), and combined Challenge and paper semantic-surface build
(22492 jobs) passed without warnings. All 17 available Davis–Kahan
comparator signatures matched. The declaration-name check kept the 49
baseline findings. The migration removes 134 net lines of Lean.

## November 27 bounded real-line spectral measure

The bounded self-adjoint consumers now take TauCeti's native spectral
measure of the operator as an everywhere-defined partial map. This retires
the separate `boundedPVM` and `boundedSelfAdjointSpectralPVM` factories.
The indicator and diagonal-measure formulas use
`IsSelfAdjoint.spectralPVM_toPMap_top` from tauceti-ai-for-science's
Forgejo #2123 at `54be75fd15440f9cd1312f7fd32b55cc2f837779` and the
bounded normal-operator calculus from #28859. The native comparison
identifies the partial-map PVM with the real-part pushforward of the bounded
PVM, so these proofs retain the original Borel bands. The retired DKPS
factories are recorded at `f4485de9b55f21252491ce4fc0981a90fddb43aa`
and `81a1db68905ea2c43403bca7b01f1f3016082a0e` (Kitware 2026, Apache-2.0).
The Forgejo integration does not identify a DKPS proof source.
[Forgejo #2123](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2123) ·
[#28859](https://github.com/TauCetiProject/TauCeti/pull/28859)

The bounded band estimate for the Appendix now applies the graph and norm
laws of the spectral cut from Jon Crall's DKPS-derived #44695
(`391615e058611f8ea2939836b382f716e2095ca4`). The complex proof keeps the
original `2 * r` bound, and the real proof transports it by the isometric
complexification. The former proof was developed at `590075db7` (Jon Crall
and Claude Fable 5, Kitware 2026, Apache-2.0).
[PR #44695](https://github.com/TauCetiProject/TauCeti/pull/44695)

The focused build (9793 jobs), full default build (22786 jobs), and
combined Challenge and paper semantic-surface build (22492 jobs) passed
without warnings. All 17 available Davis–Kahan comparator signatures
matched, and the 49 baseline name-drift findings stayed the same.

## November 27 native spectral projections and ranges

The spectral projection and range of a complex self-adjoint partial map are
now written directly as `(A.spectralPVM hA).proj B hB` and its range.
This retires the DKPS data aliases and their forwarding laws, including the
range instances and the domain-membership and action wrappers. The paper
and Challenge declarations use the original measurable sets and domain
hypotheses. DKPS derives the complement-range identity from the native
complement and orthogonal-projection laws.

The partial-map PVM and domain intertwining come from roed-math's #41596
at `81171bd524be1b4f119bb36877630bb96aaed6f8`. The abstract projection
laws come from Jon Crall's #17527 at
`fde7c341f8e9b59c5083a87835b330d15581ad8f`, adapted from the DKPS PVM
donor with Spectra ancestry. FreeBeam now uses `ProjValMeasure.range_proj_mono`,
which received its current name in #40245. The native reducing-range theorem
and orthogonal projection onto a PVM range come from tauceti-ai-for-science's
Forgejo #1964 at `c8bb063fe6bd7a441b156c5cc6e03b027dd29579`.
The projection-to-indicator rewrite uses the bounded Borel calculus from
#28859. Mathlib supplies the linear-map range criterion. The retired local
declarations were in `SpectralMeasure/Construction.lean` at `9b17124f5`.
That module was split from the original development in
`f2250101339121c5129bab32f72a44383a679c83` (Jon Crall and Claude Opus 5,
Kitware 2026, Apache-2.0).
[#41596](https://github.com/TauCetiProject/TauCeti/pull/41596) ·
[#17527](https://github.com/TauCetiProject/TauCeti/pull/17527) ·
[#40245](https://github.com/TauCetiProject/TauCeti/pull/40245) ·
[#28859](https://github.com/TauCetiProject/TauCeti/pull/28859) ·
[Forgejo #1964](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1964)

The full default build (22786 jobs), FreeBeam, and the combined Challenge
and paper semantic-surface build (22492 jobs) passed without warnings.
The Davis–Kahan comparator preflight matched all 17 available solutions.
The finite residual conformance statement now uses the solution's gap
hypothesis name. The name-drift check kept the 49 baseline findings.

## November 27 bundled Borel calculus and real-spectrum pullback

The cyclic, restriction, naturality, and spectral-projection arguments now
use `BoundedBorelFunction` from Bryan Ehrlich's #14874 and the native bounded
Borel calculus from #28859. The separate admissibility predicate and the
local algebra, norm, and indicator wrappers retire. The paper-facing
real-line calculus retains the same measurability and boundedness hypotheses.
[PR #14874](https://github.com/TauCetiProject/TauCeti/pull/14874) ·
[PR #28859](https://github.com/TauCetiProject/TauCeti/pull/28859)

The real conjugation and intertwining proofs use the native polarized
pairing from Jon Crall's DKPS-derived #18904 (`fd6b31d09255`, SA-B04).
The local matrix-element identity now follows from that pairing and the
native diagonal integral formula. The applications to DKPS's cyclic and
real spectral models remain here.
[PR #18904](https://github.com/TauCetiProject/TauCeti/pull/18904)

The isometry between the two spectral `L²` spaces now uses the native
`Lp.compMeasurePreservingₗᵢEquiv` from #1553 (`5eb11cced31a`, Cadence).
Its forward and inverse maps are still the two pullbacks along the spectral
homeomorphism. #1553 introduces a general almost-everywhere inverse-pair
construction. Direct DKPS proof descent is unestablished.
[PR #1553](https://github.com/TauCetiProject/TauCeti/pull/1553)

The focused build (9057 jobs), full default build (22786 jobs), and combined
Challenge and paper semantic-surface build (22492 jobs) passed without
warnings. The declaration-name comparison kept the 49 baseline findings.

## November 27 native finite form and Frobenius bounds

The finite sine and Ritz arguments use the point-spectrum-to-form laws
from #14418 (`1f2ab6873251`, PA-C20/C22) and the Ritz compression and
orthogonal-complement specializations from #29565 (`97bf4705f603`).
#14418 reports no vendored formalization. #29565 is a refactor of
TauCeti's Ritz tangent proof and exposes the two reusable form bounds.
The Ritz residuals and angle inequalities retain their original scope.
[PR #14418](https://github.com/TauCetiProject/TauCeti/pull/14418) ·
[PR #29565](https://github.com/TauCetiProject/TauCeti/pull/29565)

The ordered Sylvester proof and ordered Ritz-to-interval reduction use
the eigenbasis form bounds ported by Jon Crall in #13599 (`7ebf17ba0472`).
The latter also uses the native bounded eigenvalue estimate from #24932.
The remaining `Sylvester.Internal.SpectralBounds` implementations retire.
[PR #13599](https://github.com/TauCetiProject/TauCeti/pull/13599) ·
[PR #24932](https://github.com/TauCetiProject/TauCeti/pull/24932)

The pairwise Frobenius residual bound now applies #15546's constant-one
Sylvester estimate (`5ea5c7fb68f3`, SSP-B15). #15546 uses the coefficient
identity from #14951 (SSP-B04); both integrations report no vendored
formalization. The local eigenbasis calculation and Frobenius proof
retire. The DKPS projected-residual statement and finite orbit
certificate remain.
[PR #14951](https://github.com/TauCetiProject/TauCeti/pull/14951) ·
[PR #15546](https://github.com/TauCetiProject/TauCeti/pull/15546)

The focused build (9140 jobs), full default build (22788 jobs), and combined
Challenge and paper semantic-surface build (22494 jobs) passed without
warnings. The declaration-name comparison kept the 49 baseline findings.

## November 27 native interval Sylvester and finite sine bounds

The finite interval/exterior Sylvester estimates now use the two orientations
from #16061 (`2b165f38aebf`, tauceti-ai-for-science, SSP-B09/B10). The local
interval gap predicates, midpoint-shift proofs and polar-absorption proof
retire. #16061 acknowledges the DKPS implementation and explicitly states
that the TauCeti proof was written independently. The ordered-gap and
quadratic-form estimates remain local. The finite Part III Sylvester theorem
keeps its original equation and positive gap and takes the native predicate.
[PR #16061](https://github.com/TauCetiProject/TauCeti/pull/16061)

The finite residual and directed perturbation bounds now apply #16545
(`a2a2c9a9ba5c`, tauceti-ai-for-science, SSP-C17/C18). The paper's
Part III residual theorem keeps its isometric trial map and original binder
order. Theorem 6.1 keeps arbitrary trial maps and both spectral orientations.
Its reversed orientation uses the native interval bound on the complementary
subspace, followed by projection contraction. #16545 uses the accepted
Sylvester estimates and reports no vendored formalization.
[PR #16545](https://github.com/TauCetiProject/TauCeti/pull/16545)

Yu–Wang–Samworth Theorem 1 uses the native perturbation bound for every UI
seminorm and the Frobenius corollary from Jon Crall's #16691 (`d27806f7c8de`,
SSP-C21/C22). The unused local Frobenius and Ky Fan duplicates retire.
#16691 specializes #16545's estimates with the native seminorms.
[PR #16691](https://github.com/TauCetiProject/TauCeti/pull/16691)

The focused build (10896 jobs), full default build (22790 jobs), and combined
Challenge and paper semantic-surface build (22496 jobs) passed without
warnings. The declaration-name comparison kept the 49 baseline findings.

## November 27 native point-spectrum gaps and vector residual bound

The finite spectral-gap hypotheses now use `Module.End.PointSpectraSeparated`,
`PointOrderedGap`, and `PointIntervalExteriorGap` from #14532
(`7fcae82a6522`, tauceti-ai-for-science, PA-C24–PA-C29). The finite
`HybridGap` alias and the local ordered-gap conversions retire with them.
The predicates keep their original scope for signed gaps and empty spectra.
The two-block form bound, disjunction of the two internal orderings, and
bounded-operator hypotheses over full spectra retain their own statements.
The DKPS source is `8c5d195c1f64` (Jon Crall and GPT 5.6 High, Kitware 2026,
Apache-2.0). Direct DKPS proof descent in #14532 is unestablished.
[PR #14532](https://github.com/TauCetiProject/TauCeti/pull/14532)

`Module.End.PointInternalGap` from #18947 (`284013312c74`, Jon Crall,
SSP-S01) replaces the local invariance and separation predicate. The
integration explicitly credits adaptation from DKPS `Spectral/Gap.lean`.
[PR #18947](https://github.com/TauCetiProject/TauCeti/pull/18947)

The squared residual bound over arbitrary finite trial families now squares
and sums the native vector bound from #45606. Each trial value selects its
own open exclusion interval in the unwanted point spectrum. This preserves
the finite real or complex scope and includes zero gap. The family statement
and the independent eigenfamily spanning lemma stay local. The source is
`519e08272205` (Jon Crall and Claude Opus 5, Kitware 2026, Apache-2.0).
The native vector bound uses the upstream UI-norm theorem. #45606 credits
lean-CKSD for its leading-eigenvector proof.
[PR #45606](https://github.com/TauCetiProject/TauCeti/pull/45606)

The focused build (9159 jobs), full default build (22790 jobs), and combined
Challenge and paper semantic-surface build (22496 jobs) passed without
warnings. The declaration-name comparison kept the 49 baseline findings.

## November 27 native circle resolvent integral and directed sine bound

DKPS pins TauCeti at `fba9bfbf453b` with the same Mathlib
`31ce06eaadf4` and Lean `v4.37.0-rc1`. The whole-spectrum circle
endpoint now uses the contour-cycle resolvent integral from #20797
(`bdc2b3876c21`). Its original complex Banach-space statement is
preserved. The private proof via the principal part and a remainder
vanishing at infinity is retired. Its DKPS source is `440d10d3623f`
(Claude Opus 5, Kitware 2026, Apache-2.0). Direct DKPS proof
descent in #20797 is unestablished.
[PR #20797](https://github.com/TauCetiProject/TauCeti/pull/20797)

The Yu–Wang–Samworth Theorem 1 operator-norm specialization applies
`Submodule.mul_norm_sinThetaMap_le_norm_sub_of_pointIntervalExteriorGap`
from the DKPS campaign #19229 (`8d19f5b9cca5`), using the native
gap fields and continuous-map coercion. The scalar, dimension and
gap hypotheses of the paper statement are preserved. #19229 credits
adaptation from Kitware DKPS.
[PR #19229](https://github.com/TauCetiProject/TauCeti/pull/19229)

The real Corollary 1 distance bound applies the unit-vector chord
inequality from #45606 (`34405704668a`, bjbraams) to the first-display
rank-one sine bound. This retires the private sign-minimization proof
and keeps the original arbitrary sorted index and population gap.
#45606 uses native UI-norm infrastructure for the trial-vector residual
and credits lean-CKSD for the leading-eigenvector proof with existence
and uniqueness up to sign. Its target is MathematicalStatisticsHighDimensional
§8.1. DKPS retains the arbitrary-UI-norm trial-map and paper results.
[PR #45606](https://github.com/TauCetiProject/TauCeti/pull/45606)

Forgejo #7332 (`442a229ec864`, tauceti-ai-for-science) adds the Riesz
idempotent for clopen compact spectral parts in a Banach algebra for
BanachAlgebras §8.1.
The DKPS zero endpoint, total circle-integral family and moving
self-adjoint cut and continuation proofs keep their existing hypotheses.
[Forgejo #7332](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/7332)

The focused builds (10372 jobs), full default build (22790 jobs), and
combined Challenge and result semantic-surface build (22494 jobs) passed
without warnings. The name comparison reported the same 49 baseline findings.

## November 27 native bounded Borel symbols in the cyclic models

The complex and real spectrum cyclic models now take
`BoundedBorelFunction` directly. Bryan Ehrlich's #14874
(`57555a42c8b9`, SA-B01) supplies the pointwise star algebra and
measurable pullback. #19548 (`d26a5d70ae3a`, SA-B37) supplies the
supremum norm. The old symbol submodules, real-spectrum admissibility
predicate, and paper-local conjugate-symbol construction are retired.
The real-spectrum reindexing uses the two native pullbacks and is a
star algebra equivalence. It retains the original pointwise formulas
in both directions.
[PR #14874](https://github.com/TauCetiProject/TauCeti/pull/14874) ·
[PR #19548](https://github.com/TauCetiProject/TauCeti/pull/19548)

The cyclic vector evaluation and coordinate multiplication use the native
bounded Borel calculus from #28859. The squared-norm proof uses
`Lp.norm_sq_eq_integral_of_ae_eq` from Forgejo #6923 (`38116cc7d762`),
which covers arbitrary normed additive coefficient groups. DKPS retains
the cyclic-density, extension, range and unitary intertwining arguments.
Existing customers of the raw complex-spectrum admissibility predicate
use its conversion to and from the bundled symbol.
[PR #28859](https://github.com/TauCetiProject/TauCeti/pull/28859) ·
[Forgejo #6923](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/6923)

The DKPS symbol construction dates to `2696f12ced32` and the
real-spectrum transport to `3bbead40e6e5` (Jon Crall with Claude Fable 5
and Claude Opus 5 respectively, Kitware 2026, Apache-2.0). Direct DKPS
proof descent for the TauCeti implementations is unestablished.

The focused cyclic builds (8987 jobs), full default build (22676 jobs),
and combined Challenge and result semantic-surface build (22382 jobs)
passed without warnings. The name comparison reported the same 49
baseline findings.

## November 27 native real-part and conjugation APIs for Lᵖ

The real multiplicity models now use the inclusion `Lp.ofRealLI`, real
part `Lp.reCLM`, and fixed-class inverse from
`Lp.selfAdjointLinearIsometryEquiv`. TauCeti #41350
(`8c4c645994ae`, mo271) supplies these as part of the real Gelfand
representation of L∞. The multiplicity operator on a real-carried
measure preserves the native `selfAdjoint` carrier. The compression
and restriction formulas for complex and real symbols keep their
respective hypotheses. #36916 (`31c225fb24e8`) supplies the
almost-everywhere test used for the real-valued indicator witness.
[PR #41350](https://github.com/TauCetiProject/TauCeti/pull/41350) ·
[PR #36916](https://github.com/TauCetiProject/TauCeti/pull/36916)

Cyclic conjugation equivariance and multiplicity assembly now use
the native additive and normed star instances from #25667
(`1cc9a0c7d67e`, tauceti-ai-for-science). The arbitrary-exponent norm
of the scalar inclusion comes from #40879 (`d2255bc079f6`, chrisflav).
DKPS retains the arbitrary-exponent conjugation norm, real-representative
characterizations, and inverse identities for the underlying
`ContinuousLinearMap.compLp` operations, including the range (p < 1).
[PR #25667](https://github.com/TauCetiProject/TauCeti/pull/25667) ·
[PR #40879](https://github.com/TauCetiProject/TauCeti/pull/40879)

DKPS's earlier constructions are anchored at `afc94f37f381` and
`1963e7be30ab1` (Jon Crall, Claude Opus 5, and GPT-5.6 Sol as credited
in the source headers, Kitware 2026, Apache-2.0). The integrations
supply overlapping mathematics. Direct DKPS proof descent is
unestablished.

The focused build (8989 jobs), full default build (22676 jobs), and
combined Challenge and result semantic-surface build (22382 jobs) passed
without warnings. The name comparison reported the same 49 baseline
findings.

## November 27 native L² measure transport and partition maps

Spectral multiplicity relabelling now uses Mathlib's pullback isometry and
TauCeti's a.e.-inverse equivalence. Cadence's #1553
(`5eb11cced31a`) predates the DKPS pullback. #22591
(`bdf22f14679e`) reduces the equivalence to one a.e. inverse, which
eliminates the reverse witness in the rank-map relabelling. The unitary for
an arbitrary measurable embedding keeps its original scope and derives
surjectivity from the comap range criterion added by #32264
(`d4aa217ecd93`).
[PR #1553](https://github.com/TauCetiProject/TauCeti/pull/1553) ·
[PR #22591](https://github.com/TauCetiProject/TauCeti/pull/22591) ·
[PR #32264](https://github.com/TauCetiProject/TauCeti/pull/32264)

The countable Hilbert partition uses Mathlib's arbitrary-set restriction
and the extension-by-zero isometry from #4273 (`0b8ad89aa80d`), generalized
to null-measurable sets in #36225 (`69603db32e89`). Forgejo #2381
(`75e6fb4148ab`) identifies its range after casting to the whole space.
Forgejo #1314 (`5c121efb1ced`) supplies the orthogonality test for the density
argument. Slice-sum assembly uses Kim Morrison's equal-measure cast from
#2071 (`a5d2ff395790`), which predates the local cast, and its application
equation from #2167 (`af8211044881`).
[PR #4273](https://github.com/TauCetiProject/TauCeti/pull/4273) ·
[PR #36225](https://github.com/TauCetiProject/TauCeti/pull/36225) ·
[Forgejo #2381](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2381) ·
[Forgejo #1314](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1314) ·
[PR #2071](https://github.com/TauCetiProject/TauCeti/pull/2071) ·
[PR #2167](https://github.com/TauCetiProject/TauCeti/pull/2167)

The retired DKPS constructions are anchored at `667002b37885`
(`LpComp`, `LpRestrict`) and `4c5019e435d2` (`LpSliceSum`), credited to
Jon Crall and Claude Opus 5 at introduction (Kitware 2026, Apache-2.0).
The later TauCeti integrations have unestablished DKPS proof descent.
DKPS retains the partition theorem for arbitrary countable measurable
partitions covering a.e., the slice-sum assembly, and the multiplication
and conjugation intertwiners over the canonical maps. The TauCeti pin remains
`dde09e0dce`.

The focused build (7680 jobs), full default build (22676 jobs), and
combined Challenge and result semantic-surface build (22386 jobs) passed
without warnings. The declaration-name comparison found the same 49 baseline
findings.

## November 27 native bounded symbols throughout spectral multiplicity

All DKPS callers now use `MeasureTheory.Lp.multiplicationOperator` with native
`L∞` classes. The last complex `TauCeti.mulLp` forwarding operator and its
original (L²) construction lemmas retire. A bounded measurable representative
is packaged as an `L∞` value by `boundedSymbolLp`. This preserves the
original measurable-function entry points and the operator and measure
hypotheses in the Radon–Nikodym, restriction, relabelling, slice-sum, continuous
and Borel calculus, multiplicity uniqueness, and FreeBeam results.
The real FreeBeam perturbation uses the same native operator, retiring
the separate real multiplier construction. Its almost-everywhere formula,
norm bound and symmetry remain at the original hypotheses.

Almost-everywhere equations are checked at the symbol class. Addition,
composition, constants, operator norm and adjoints use the native operator
laws from #17156 and their generalized forms from #42114. DKPS retains the
Radon–Nikodym and other measure-transport intertwiners, multiplicity proofs,
and the functional-calculus computation for the composed symbol. The local
multiplication proof is anchored at `c809e2a61` and the algebra at `c30d516d3`
(Jon Crall, Claude Fable 5 and Claude Opus 5 as credited in the source files,
Kitware 2026, Apache-2.0). The TauCeti pin stays `dde09e0dce`.
[PR #17156](https://github.com/TauCetiProject/TauCeti/pull/17156) ·
[PR #42114](https://github.com/TauCetiProject/TauCeti/pull/42114)

The focused build (9641 jobs), full build (22672 jobs), and combined
Challenge and result semantic-surface audit (22382 jobs) passed without
warnings. The declaration-name comparison found the same 49 baseline
findings after the five retired FreeBeam helpers were marked in the
namespace migration map.

## November 27 native spectral multiplication

The real- and complex-spectrum cyclic models and the field-indexed
multiplicity model now use `MeasureTheory.Lp.multiplicationOperator` on
their bounded coordinate classes. The cyclic intertwining laws and the
real/complex transport of the multiplicity model retain their original
measure and scalar hypotheses. The accepted bounded multiplier came from
David Roe's #17156 (Toeplitz T1, integration
`de7eb9dbeb51adc2e4af516b39323ee9fbb3a661`). Chrisflav's #42114 generalized it
to `1 ≤ p ≤ ∞` and supplied the maximal multiplier, the bridge to bounded
multiplication, and the essential-range spectrum (UO-A07/A08, integration
`a2b67ea6712e1b6d8e50830aaedb776b5cace143`).
[PR #17156](https://github.com/TauCetiProject/TauCeti/pull/17156) ·
[PR #42114](https://github.com/TauCetiProject/TauCeti/pull/42114)

DKPS identifies the bounded operator's spectrum with the support of the
pushforward measure by composing the native maximal-multiplication bridge,
its spectrum formula, and the spectrum comparison for a total partial map.
The almost-everywhere spectrum membership used by the functional calculus
follows from Mathlib's support theorem. This retires the inverse estimate
and indicator-vector contradiction. At this checkpoint the general complex
`mulLp` entry point delegated to the native operator. The subsequent
bounded-symbol migration above retires that entry point.

Original DKPS sources are `2696f12ce`, `b5ef92d27`, `df351cd5d`, `c809e2a61`
and `c30d516d3` (Jon Crall, Claude Fable 5 and Claude Opus 5 as credited in the
respective modules, Kitware 2026, Apache-2.0). The upstream contribution
uses Mathlib's heterogeneous `Lp` multiplication. Direct DKPS proof descent
is unestablished. The pin remains `dde09e0dcec0e44e75739723bb2ba5baae6ae417`.

The focused build (9601 jobs), full build (22672 jobs), and combined
Challenge and result semantic-surface audit (22382 jobs) passed without
warnings. The declaration-name comparison found the same 49 findings
before and after this migration.

## November 27 native trace for nuclear transport

DKPS now pins TauCeti `dde09e0dcec0e44e75739723bb2ba5baae6ae417` with
the same Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
The nuclear transport certificates use `ContinuousLinearMap.trace` from
Forgejo #2779 at `2c2413104ab4d158e8a1b74b54684da6cc81d444`, accepted head
`450d8acf8f789d8bb28afbf552ed333ae3dc66aa`. Their existing finite-cost
hypotheses provide trace-class membership for every trace argument. The
native trace supplies the diagonal series, basis independence, linearity,
trace-norm bound, adjoint law and rectangular cyclicity. The old DKPS
definition was a chosen-basis sum on all bounded endomorphisms. The two
definitions agree on the trace class, the scope used by these certificates.
[Forgejo #2779](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2779)

The same migration uses `ContinuousLinearMap.trace_adjoint_comp_self` from
#46753 at `32ff1cb530ef1e94e4c330d30946f13947b6a4b2`, accepted head
`e1fe9c0a7087bb99bede1b87ed74ee6bc20ab14f`. Native Hilbert–Schmidt product
membership, absolute summability, trace pairing and cyclicity supersede
the local product trace engine. DKPS retains the real trace equality
criterion for positivity, the projected-unitary defect and its rigidity,
the all-energy nuclear Gram identity, and Hilbert–Schmidt energy polarization
and its equality case. The absolute diagonal summability theorem for a single
trace-class operator now applies the native Hilbert–Schmidt pairing bound to
its two polar factors. The redundant complex-only specializations retire.
[PR #46753](https://github.com/TauCetiProject/TauCeti/pull/46753)

The old donor proofs are anchored at `1a9952ca8`, `a05470cf1` and `ff3c1657d`
(Jon Crall and GPT-6 Codex, Kitware 2026, Apache-2.0). TauCeti's trace proof
uses a summable rank-one expansion and its product proof uses the expansion
through a Hilbert basis of the intermediate space. The retired DKPS
arguments used square-root polar factorization and columns. Direct DKPS
proof descent is unestablished for either contribution.

The focused build (9463 jobs), full build (22644 jobs), and combined
Challenge and result semantic-surface audit (22362 jobs) passed without
warnings. The declaration-name comparison found the same 49 findings
before and after this migration.

## November 27 canonical real-calculus instance

The paper and donor modules now infer
`ContinuousLinearMap.instContinuousFunctionalCalculusRCLikeIsSelfAdjoint`
from #16260 (PD-A10, integration `831b47b60d27ea7de6b01449e708937cbf82a44e`).
This retires `ContinuousLinearMap.continuousFunctionalCalculusReal` from
DKPS `342438a6635f6d117987cbc160163f797472f154` (Jon Crall and Claude
Opus 5, Kitware 2026, Apache-2.0), along with its local activations.
The algebra and scalar-tower instances still activate locally to preserve
scalar elaboration. TauCeti independently developed the general
realification proof and retained the original DKPS credit for the real
Hilbert-space calculus it builds on.
[PR #16260](https://github.com/TauCetiProject/TauCeti/pull/16260)

The focused build (10959 jobs), full default build (22612 jobs), and combined
Challenge and result semantic-surface audit (22330 jobs) passed without warnings.

## November 27 Cayley and continuous-calculus intertwining

The DKPS spectral projection naturality theorem now uses `LinearPMap.Intertwines.comp_cayley_eq`
from #16184 (SA-D33/D34, integration `78d22ee9e5dad58dbb36f72e7d9fb817c3aa2629`)
and the bounded spectral commutant from #28859. The rectangular real continuous
calculus proof restricts scalars and applies the same #16184 integration's
`ContinuousLinearMap.comp_cfc_eq_cfc_comp`, using realification from #16260
and the spectrum and calculus transport laws from #34009. The original
continuity hypothesis on the union of the two spectra suffices over every
`RCLike` field, including in infinite dimension.
[PR #16184](https://github.com/TauCetiProject/TauCeti/pull/16184) ·
[PR #16260](https://github.com/TauCetiProject/TauCeti/pull/16260) ·
[PR #34009](https://github.com/TauCetiProject/TauCeti/pull/34009) ·
[PR #28859](https://github.com/TauCetiProject/TauCeti/pull/28859)

The local compact-symbol proof engines, Cayley helper and two-sided resolvent
facade retire. The accepted two-sided law came from #15674 (SA-D31/D32,
integration `8d3388cdba32302fd18e56cd33247e96c6ccd309`). DKPS retains the
asymmetric one-sided resolvent comparison and its arbitrary-dimensional
eigenvector formulation. The older DKPS sources are `1c3a75354`, `cf073b9a2`
and `9b6bf0033` for intertwining and `ced824d83` for spectral projection
naturality (Jon Crall and, in the latter module, Claude Opus 5, Kitware 2026,
Apache-2.0). #16184 credits Mathlib's `Commute.cfcHom` proof. #16260 separately
keeps credit for the older DKPS real calculus and discloses independently
written realification proofs. These dependencies do not establish proof descent
from the retired DKPS declarations.
[PR #15674](https://github.com/TauCetiProject/TauCeti/pull/15674)

The focused build (8911 jobs), full default build (22612 jobs), and combined
Challenge and result semantic-surface audit (22330 jobs) passed without warnings.

## November 27 compact-time Yosida convergence consumption

TauCeti accepted our SA-E24 submission from head
`c00248fbb5d67ac97142e3815566f2390bdcf111` at
`f0f7c4b96aba257ab68e23f04a4e2bbd141b0532`. DKPS pins that integration
with its existing exact Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
and Lean v4.37.0-rc1.
[PR #30736](https://github.com/TauCetiProject/TauCeti/pull/30736) ·
[Accepted commit](https://github.com/TauCetiProject/TauCeti/commit/f0f7c4b96aba257ab68e23f04a4e2bbd141b0532)

The native
`IsSelfAdjoint.uniformCauchySeqOn_exp_smul_I_smul_symmetricYosidaApproximation_apply`
covers every vector and every bounded real-time set for signed real
shifts along `cocompact ℝ`. Pulling back along the cofinal positive-integer
cast supplies the fixed-time Cauchy fact used by the existing limit flow
and uniform convergence on bounded time intervals. Strong continuity
now follows from the continuous bounded-group orbits. This retires
`norm_yosidaFlow_sub_le`, `cauchySeq_yosidaFlow_of_mem_domain`,
`cauchySeq_yosidaFlow` and `continuous_expLimit_of_mem_domain`. The
quantitative time-displacement bound and the Stone generator proof still
use their local arguments. This is the SA-E24 convergence input to those
arguments.

The accepted proof adapts DKPS's Duhamel and density strategy at
`b9a02d00c` (Jon Crall and Claude Opus 5, Kitware 2026, Apache-2.0).
The Duhamel argument descends from
`Spectra/YosidaHille/Approximation/Commutation.lean` at
`8dbaaf6728d1342ae16acf79fd7eef7c59b37e63` (Adam Bornemann, Spectra
Formalization Project, Apache-2.0). The shared bounded-generator criterion
is used by both the real and complex upstream Yosida proofs.
The retained signed-time Duhamel estimate calls the native complex
comparison on nonnegative times and uses time reversal for negative times.
The pin also adopts the moved Frobenius and PiLp imports. Existing orthonormal
eigenbasis applications pass their underlying bases to the generalized
eigenvalue identification theorem.
`ContinuousLinearMap.restrictScalars_exp` generalizes the transport already
in native bounded Stone theory.

The focused Yosida, Stone uniqueness and spectral-projection build
(7720 jobs), the full default build (22616 jobs) and `lake build Challenge`
(20790 jobs) passed without warnings on the existing ext4-backed cache.

## November 27 Rosenblum, spectral support and half-line form bounds

The disjoint-spectrum Sylvester uniqueness results now use
`LinearPMap.Intertwines.eq_zero_of_disjoint_spectrum` and
`LinearPMap.SylvesterEquation.eq_of_disjoint_spectrum` from #38148 at
`319186790ad16c0efd2951975077a03f2288dcbd`, accepted head
`f0cb6cfca448da61d0691b2e28e9f98012c3b15d`. The integration by
tauceti-ai-for-science uses the accepted DKPS-derived Sylvester interface
and a continuous Cayley symbol that vanishes at the shared pole. DKPS's
removed proof used damped real spectral separators and a strong limit.
The local source is `47e8c0b597ccae555e135b6947d3955ac5049efe`
(Jon Crall and Claude Opus 5, Kitware 2026, Apache-2.0). The native
uniqueness proof is a separate development. The DKPS paper statements
retain the complex domain-aware scope and disjointness hypothesis.
[PR #38148](https://github.com/TauCetiProject/TauCeti/pull/38148)

The local `SpectralSupport` and `SpectralFormBounds` modules retire.
The paper and donor consumers use the native support and half-line
form criteria from roed-math's #41596 at
`81171bd524be1b4f119bb36877630bb96aaed6f8`, covering SA-E08 and
SA-E11/E12. The two vector-local bounds used in min–max derive from the
same integration's spectral-range estimates (SA-E13). A vector killed
by the closed half-line projection lies in the complementary range,
which supplies the native hypothesis directly. This removes both
interval limit arguments and preserves their endpoint hypotheses.
The earlier support and form proofs are at
`e16bb824dc5c906fbaf341fefbe68aa65ee0ecdb` (Jon Crall and Claude
Opus 5), and the vector-local proofs originated at
`028207b91ec15a8c178efe95ebbfe75b2e078a52` (Jon Crall, OpenAI
GPT-5.6 Thinking, Claude Opus 5, Kitware 2026, Apache-2.0).
[PR #41596](https://github.com/TauCetiProject/TauCeti/pull/41596)

This slice removes 1042 net lines of Lean. The focused build (10051 jobs),
full default build (22612 jobs), Challenge (20786 jobs) and Hilbert–Schmidt
Sylvester audit (9559 jobs) passed without warnings.

## November 27 spectral projection and resolvent consumption

The spectral projection proofs now use
`IsSelfAdjoint.intertwines_spectralPVM_proj` and
`IsSelfAdjoint.commute_spectralPVM_proj_resolvent` from roed-math's #41596
integration `81171bd524be1b4f119bb36877630bb96aaed6f8`, accepted head
`81ac90ae300b8a13dab49958b113afdcfb02fa71`. The resolvent commutation
applies at every point of the native resolvent set. DKPS removes its
separate Cayley resolvent-symbol construction and diagonal integral proof.
The original DKPS construction was developed by Jon Crall and Claude
Opus 5 (Kitware 2026, Apache-2.0) and split into the construction module at
`f2250101339121c5129bab32f72a44383a679c83`. Its classical Cayley route
replaced Spectra's Herglotz/Poisson construction.
[PR #41596](https://github.com/TauCetiProject/TauCeti/pull/41596)

The real and complex conjugation arguments use the native PVM pushforward.
They share `Complex.inverseCayleyCoord` from our auxiliary #29129 replay
`557acd65e46af69e3208452678c225b6d75141bf`. The pole-nullity input comes
from kim-em's Forgejo #1165 integration `fb45507f3f0cacc2e9c175ed29acd861bea8bc8b`.
The orthogonal projection onto each spectral range uses
`ProjValMeasure.starProjection_range_proj` from Forgejo #1964. The two
other-contributor integrations are distinct from the DKPS coordinate submission.
[PR #29129](https://github.com/TauCetiProject/TauCeti/pull/29129) ·
[Forgejo #1165](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1165) ·
[Forgejo #1964](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1964)

The real interval cutoffs use `ProjValMeasure.tendsto_proj_apply` from
chrisflav's #43205 at `53cb857c7f0558aea91b355f1b354e2f86c4d7a6`, with
eventual membership supplied by the absolute-value bound. The cyclic model
uses `ContinuousLinearMap.norm_sq_borelCalculus_apply` from #28859, retiring
the DKPS norm-square proof introduced at `c24e4ed2422fd46929e7198a9b139db23f18cbb4`
(Jon Crall and Claude Fable 5, Kitware 2026, Apache-2.0). The cyclic and
real descent constructions retain their original complex and real scopes.
[PR #43205](https://github.com/TauCetiProject/TauCeti/pull/43205) ·
[PR #28859](https://github.com/TauCetiProject/TauCeti/pull/28859)

This slice removes 690 net lines of Lean. Focused compilation (8945 jobs),
the full default build (22616 jobs), `lake build Challenge` (20790 jobs)
and the source semantic-surface target (12483 jobs) passed without warnings.

## November 27 bounded Borel calculus consumption

The bounded normal-operator calculus now uses `ContinuousLinearMap.borelCalculus`
and `ContinuousLinearMap.spectralPVM` from the accepted #28859 integration
`0ec5eb534c79f6de1055a7a522d295f35550b996`, head
`6d0a839823911d3f4639b5229e6e143e7c03622a` (tauceti-ai-for-science,
David Roe, Apache-2.0). Its PVM is built using the representation measure
from #27902. The integration cites Conway and Rudin for its construction.
[PR #28859](https://github.com/TauCetiProject/TauCeti/pull/28859) ·
[Accepted commit](https://github.com/TauCetiProject/TauCeti/commit/0ec5eb534c79f6de1055a7a522d295f35550b996)

DKPS's earlier implementation used polarization and continuous approximation
to construct each operator and prove the algebra laws (Jon Crall and Claude
Opus 5, Kitware 2026, Apache-2.0, at `8f3c8ef9b` and `1a20ed0ac`).
The native star algebra homomorphism supplies those laws. Its diagonal
identity recovers the polarized integral formula used by the conjugation
and change-of-representation proofs. The real-coordinate PVM now uses
`ProjValMeasure.map`, which replaces the separate indicator intersection,
diagonal finiteness and total projection proofs.

The two bounded half-line form estimates use `IsSelfAdjoint.spectralPVM_toPMap_top`
from Forgejo #2123 and the native form estimates on the complementary
spectral ranges. The scalar types and half-line hypotheses are preserved.
This checkpoint preceded the bundled-symbol migration recorded above.
[Forgejo #2123](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2123)

The backport removes 968 net lines of Lean. The focused build (8839 jobs),
full default build (22616 jobs) and `lake build Challenge` (20790 jobs)
passed without warnings on the ext4-backed cache.

## November 27 census of other contributors' OperatorTheory integrations

The review compares accepted TauCeti main `0be4294580a29a23dc04f8d6dc5c80ba83a11ea5`
with the current OperatorTheory roadmap at `c3438fc0d5217918e71e3e2e359e0fa37971e32e`
and the DKPS donors. The migration uses the installed pin
`0225663554f035014705ec78e8b721fd067b82b9`. Intention #776 has expired. The
table records the verified integrations relevant to the reviewed donors and
their neighboring roadmap items. Proof descent is undisclosed where the
integration does not identify a DKPS proof source.
[Roadmap revision](https://github.com/TauCetiProject/TauCetiRoadmap/tree/c3438fc0d5217918e71e3e2e359e0fa37971e32e/TauCetiRoadmap/OperatorTheory)

| Roadmap item | Supplier and integration | DKPS disposition |
| --- | --- | --- |
| SA-E09/E10, spectral restriction and gap resolvent | tauceti-ai-for-science, [Forgejo #1964](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1964), `c8bb063fe6bd7a441b156c5cc6e03b027dd29579` | Earlier DKPS results used domain invariance and a direct Cayley-symbol inverse. The accepted proof uses native reducing restrictions and a norm lower bound from the spectral projections on the two sides of the gap. Consume the restriction, self-adjointness, projection-range APIs and gap resolvent. |
| SA-E11–E13, form bounds from spectral support | roed-math, [#41596](https://github.com/TauCetiProject/TauCeti/pull/41596), `81171bd524be1b4f119bb36877630bb96aaed6f8` | Consume the two half-line form bounds directly, including at the interval endpoints and on the zero spectral range. Retire the local interval form-bound proof. The same integration supplies the earlier Cayley PVM and resolvent APIs. The current roadmap also asks for a named resolvent predicate and the operator's full second-moment domain and action. |
| SA-E44/E45, uniqueness and bounded compatibility | tauceti-ai-for-science, [Forgejo #2123](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2123), `54be75fd15440f9cd1312f7fd32b55cc2f837779` | `IsSelfAdjoint.eq_spectralPVM_iff` and `spectralPVM_toPMap_top` give the uniqueness characterization and pushforward comparison. The current E.1 also asks for the packaged `existsUnique_isSpectralMeasure` statement. The bounded Borel migration above consumes the pushforward comparison for the half-line form estimates. The unbundled symbol interface and resolvent-specific consumers still need direct native applications. |
| SSP-B16 prerequisite, bounded pairwise π/2 estimate | tauceti-ai-for-science, [Forgejo #2441](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2441), `e5d890fd73f8e616241142c58517ef7212010e18` | Consume `ContinuousLinearMap.mul_norm_le_pi_div_two_mul_norm_sylvester_apply` after the existing RCLike transport. The native proof passes through finite spectral sums. The explicit Fourier inverse, compactness and arbitrary-dimensional Ky Fan estimates still need the DKPS solution formula. Full SSP-B16 concerns partial operators. |
| SA-C37/C38/C41/C43, graph-norm estimates and closedness | tauceti-ai-for-science, [#42625](https://github.com/TauCetiProject/TauCeti/pull/42625), `d9704e3dae1ce39cc314e19c43e26a0ab12e1277` | Retire the unused scalar graph-norm definition and four laws. The canonical norm is `‖A.toGraphSpace x‖`, with the square identity and nonnegativity supplied by `norm_toGraphSpace_sq` from Forgejo #1197 and `norm_nonneg`. The free-beam graph embedding retains its separate analytic closedness argument. |
| UO-A01 and integral-side UO-A02, unbounded spectral integral | chrisflav, [#43205](https://github.com/TauCetiProject/TauCeti/pull/43205), `53cb857c7f0558aea91b355f1b354e2f86c4d7a6` | Native `ProjValMeasure.spectralIntegral` supplies the maximal second-moment domain, action, norm, adjoint and normality laws. Its generic strong projection convergence theorem now supplies the DKPS bounded cutoff limit. Recovery of an arbitrary existing self-adjoint operator as the identity spectral integral is a separate comparison. |
| UO-D01, half-plane deficiency constancy | tauceti-ai-for-science, [#42251](https://github.com/TauCetiProject/TauCeti/pull/42251), `28431ae2d2e52ea544a7d8d71a0a104a8f283f24` | The native linear-isometry equivalences give constancy on each half-plane. The extension criterion is a separate dependency of the roadmap item. There is no DKPS deficiency-subspace carrier to retire. |
| UO-D01a, symmetric resolvent alternatives | roed-math, [#41331](https://github.com/TauCetiProject/TauCeti/pull/41331), `4f67ec09bbbd56bc6f86ab21f423f21674d18944`, and kim-em, [Forgejo #1116](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1116), `52416fb69860317c3f27734f248a7949bc14bc27` | Accepted four-alternative results for symmetric partial operators have broader hypotheses than DKPS's self-adjoint nonreal resolvent facts. No duplicate four-alternative proof was found. |
| Toeplitz §1.2 and §3.4 prerequisites | tauceti-ai-for-science, [Forgejo #2128](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2128), `17a078777d1d063560a42174b0f583771b73c229`, and [#42005](https://github.com/TauCetiProject/TauCeti/pull/42005), `0e8569f7db69522783a36639543207307e01c89f` | The harmonic-majorant model of Hardy space and finite-product Fredholm/index laws landed separately. The DKPS binary index proof was already retired through our #44700. These results supply parts of the corresponding Toeplitz sections. |
| OperatorIdeals §B2 diagonal check, membership clauses | tauceti-ai-for-science, [#46766](https://github.com/TauCetiProject/TauCeti/pull/46766), `a010562cb94530c5c5d115ecb6d20c828dc7f829` | This AutomorphicSpectralTheory submission also proves that the `1/(n+1)` diagonal is Hilbert–Schmidt and outside trace class. The exact energy and full Schatten classification are separate. There is no matching DKPS example proof to retire. |
| Trace-class API used by the DKPS nuclear transport certificates | tauceti-ai-for-science, [Forgejo #2779](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2779), `2c2413104ab4d158e8a1b74b54684da6cc81d444` | Consumed. The VonNeumannAlgebras contribution supplies the native trace and its laws. The certificates use it at trace-class scope through their original finite-cost hypotheses. |
| Hilbert–Schmidt products and trace pairing for OperatorIdeals consumers | tauceti-ai-for-science, [#46753](https://github.com/TauCetiProject/TauCeti/pull/46753), `32ff1cb530ef1e94e4c330d30946f13947b6a4b2` | Consumed at the November 27 pin. The VonNeumannAlgebras contribution supplies the product and pairing laws. The projected-unitary defect and positivity proof use its Gram trace. The local energy polarization and equality theorem remain. |

DKPS keeps the named spectral subspace and restriction in the paper-facing
statements. The restriction now uses native `LinearPMap.restrict`; the
proofs use its domain characterization and the inclusion intertwining law.
The previously local PVM-range donor is deleted, including its range aliases
and projection and completeness proofs. Its ancestry runs through
`DavisKahan/SpectralTheory/PVMSubspace.lean` and the former Spectra-backed
bridge (Jon Crall and OpenAI GPT-5.6 Thinking, Kitware 2026, Apache 2.0).
The extraction manifest records the source and replacement declaration names.

Our [#30736](https://github.com/TauCetiProject/TauCeti/pull/30736) was accepted
as `f0f7c4b96aba257ab68e23f04a4e2bbd141b0532` from head
`c00248fbb5d67ac97142e3815566f2390bdcf111`. This delivers SA-E24. The
separate consumption above moves DKPS to that integration. Our
[#29129](https://github.com/TauCetiProject/TauCeti/pull/29129)
has the previously recorded narrower auxiliary integration
`557acd65e46af69e3208452678c225b6d75141bf`. The Cayley-coordinate API was
accepted there. The native Cayley PVM construction is supplied by #41596 and
its follow-up, Forgejo #1165 at `fb45507f3f0cacc2e9c175ed29acd861bea8bc8b`.
[Forgejo #1165](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1165)
The accepted #30736 and the two #29129 dispositions are separate ledger entries
from the other contributors' proofs.

Validation on the existing ext4-backed Lake cache: the focused build passed
(9647 jobs) and the Section 2 consumer check passed (10149 jobs). The full
default build (22416 jobs) and `lake build Challenge` (20602 jobs) passed without
warnings. The migration removes 927 net lines of Lean.

## November 26 opposite-shift Toeplitz consumption

TauCeti accepted the DKPS opposite-shift example at `0225663554f035014705ec78e8b721fd067b82b9`, from
Erotemic's submitted head `6c71d1289130f9b379a1a5d6d42204080d86196f`. The port
adapts the Kitware example at `d1c0bf02e` and its later generalizations by
Jon Crall and OpenAI gpt-6.1-sol (Kitware 2026, Apache 2.0).
[PR #44700](https://github.com/TauCetiProject/TauCeti/pull/44700) ·
[Accepted commit](https://github.com/TauCetiProject/TauCeti/commit/0225663554f035014705ec78e8b721fd067b82b9)

DKPS pins the integration revision with Lean v4.37.0-rc1 and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The five local donor files under
`Analysis/Fourier/Hardy/{Block/Basic,Block/FiniteSection,OppositeShifts}`,
`Analysis/Fredholm/Prod`, and `Analysis/Matrix/EuclideanLin` retire. The
accepted modules supply the example, block coordinates and compression,
matrix entry evaluation, row action, and binary Fredholm index. Native
Hilbert-basis reindexing and natural quotient/remainder evaluation give the
unused local arbitrary-index formula. The extraction manifest records the
source and final declaration names. The pin also moves the Sylvester and
acute-projection imports and requires explicit projection, square-root and
functional-calculus APIs in a few older proofs. The focused native build
(8354 jobs), importing and axiom probes, full DKPS build (22412 jobs),
and Challenge (20598 jobs) all passed without warnings.

This delivers the opposite-shift counterexample in Toeplitz Layer 6 §6.1.
The two Fourier coefficient examples remain separate. The rank-one
block/scalar section comparison in §4.1 can use the new section API and needs
its own compatibility proof. See the campaign ledger for the adjacent
stability and matrix-index work.

November 24–26 review history:

- [#30736](https://github.com/TauCetiProject/TauCeti/pull/30736) at
  `c00248fbb5d67ac97142e3815566f2390bdcf111` exposes the SA-E24
  `UniformCauchySeqOn` endpoint along cocompact real shifts on every bounded
  time set. A Lean probe derives the earlier positive-integer estimate.
  `ContinuousLinearMap.restrictScalars_exp` generalizes the accepted private
  Stone proof to RCLike endomorphisms. Stone now applies it directly. The
  Duhamel and convergence ancestry remains DKPS/Spectra. The latest repair
  makes the scalar casts explicit at both Yosida call sites and documents the
  simultaneous distance bound in the shared metric criterion.
  Focused compilation (6448 jobs) and lint, axiom and style checks passed.
- #44700 at `6c71d1289130f9b379a1a5d6d42204080d86196f` covers the opposite-shift example in Toeplitz Layer 6 §6.1.
  The block-section and inverse matrix entry APIs now use the
  `ContinuousLinearMap` namespace. Arbitrary basis coordinates follow from
  the native reindexing formula. The existing Schur-complement proof uses
  `IsFredholm.index_prodMap`. Focused compilation (7692 jobs) and lint, axiom
  and style checks passed. [PR #44700](https://github.com/TauCetiProject/TauCeti/pull/44700)

Both branches were open at those checkpoints. DKPS Lean sources and dependency pins are
unchanged. Current evidence is in the shared campaign `waves/2026-11-24/`.

November 24 Stone norm-wrapper cleanup for #30736 at
`586724517ca9dee58cda5ac92e9d2a0c6b5c366d` deletes the duplicate public `norm_exp_smul_I_le`.
The Yosida theorem now proves one local norm bound directly from accepted
`IsUnitary.opNorm_le_one`, normalizing the bounded Stone time slice and restricted
scalar norm once. Both uses share it at `t` and `s * t`. The shared real/complex
uniform-Cauchy criterion and mathematical endpoint signatures are unchanged.

Focused Uniform build (6446 jobs), all 15 linters on the two changed modules,
standard axiom/signature checks and trusted source style/header checks on six
PR files pass without warnings. Earlier checks of unchanged modules are retained.
No DKPS Lean source or accepted pin changed, so its builds are not repeated.
This remains an unmerged SA-E24 submission, without accepted integration or local
retirement credit. Exact review evidence, current source bundle and PR body:
shared campaign `waves/2026-11-24/pr30736/stone-local-review.json` and its packet.
Refresh the description with
`bash waves/2026-11-24/update-pr-descriptions.sh 30736`.

November 24 later #44700 wrapper cleanup: pushed head `b7d2a27b39afb131eabad1d0de3e491cff2ca590`
addresses the new reuse/proof-quality requests on 6f6cfc3. The block coordinate
unit proof uses native `Orthonormal.synthesisMapIsometry_single` directly,
bridging its classical equality instance to the concrete finite-index instance
by `Subsingleton.elim`. The accepted theorem's signature is unchanged. Remove
`blockFiniteSectionIndexEquiv_symm_fst`, `blockFiniteSectionIndexEquiv_symm_snd`
and `ContinuousLinearMap.IsFredholm.index_conj_prodMap`. The example now uses
native coordinate invariance and general `IsFredholm.index_prodMap` directly;
no instance boilerplate returns to it. Native inverse/cast APIs still compute
arbitrary quotient/remainder coordinates, checked by external probes.

These are unmerged donor/API refinements, without new accepted roadmap or
upstream-consumption retirement credit. Original source names, authors/license
and the opposite-shift mathematical endpoints remain accounted for. Current
requests reverse earlier explicit public-wrapper requests; exact review links,
a clearly identified reply and a guarded host posting command are in the
shared campaign packet `waves/2026-11-24/pr44700/`. No comment was posted by
the agent. Native focused build (7688 jobs), all 15 linters on the three changed
modules and trusted style/header checks on seven PR files pass without warnings.
The same donor changes pass focused compilation (7696 jobs), full default
build (22356 jobs), Challenge (20252 jobs) and all 15 linters on the three changed
donor modules, without warnings. Logs are in the shared campaign packet.
Accepted pins are unchanged.

November 24 later #30736 reuse repair: current pushed head is `679445c86362d04ff5b196ab339e6c2ecab2a8c5`.
One `TauCeti.Semigroups.uniformCauchySeqOn_exp_smul_apply_of_tendsto` now combines
the Duhamel comparison and metric criterion for both real and complex Yosida
proofs. It accepts arbitrary filters, eventual pairwise commutation, convergence
on a vector and exponential bounds only along the required time segments. The
signed-time rescaling occurs inside that criterion. The existing pointwise
comparison now needs bounds only on its finite time segment. The unmerged
complex-only wrapper and its Exponential module are deleted.

The same SA-E24 scope and original Spectra/DKPS notices are retained. The accepted
real comparison is an upstream dependency, not newly attributed to DKPS. The
submission remains unmerged; this is neither acceptance nor a local donor
retirement. Focused build (6448 jobs), all 15 linters on six modules, standard
axiom reports and trusted style/header checks pass. This follow-up changes only
TauCeti PR sources and DKPS documentation: accepted pins and DKPS Lean sources
are unchanged, so its earlier full/Challenge validation is not repeated.
Evidence and current PR body: shared campaign `waves/2026-11-24/pr30736/`.
Refresh the body on the credentialed host with
`bash waves/2026-11-24/update-pr-descriptions.sh 30736`.

November 24 review repair: [#30736](https://github.com/TauCetiProject/TauCeti/pull/30736)
is pushed at `6eac60075a1f0d537ee27249189f08506c3e2835`. The existing TauCeti real commuting-exponential
comparison is generalized to RCLike operators with real time; the complex proof
applies it directly, and Stone's scalar-transport lemma is private again. This
refines the submitted SA-E24 proof; it does not attribute the accepted real
comparison to DKPS. Native focused build (6454 jobs), all 15 linters on seven
modules, axiom and trusted style checks pass.

[#44700](https://github.com/TauCetiProject/TauCeti/pull/44700) is pushed at
`6f6cfc3da2c320ed37cc180d102be89499cd2cd4`. Native lower synthesis, inverse equivalence and determinant
APIs replace the remaining proof detours. The scalar entry bridge explicitly
normalizes PiLp evaluation. New `ContinuousLinearMap.IsFredholm.index_prodMap`
packages the product-index formula for distinct domains/codomains, without
extra topological-group or scalar-continuity assumptions; the conjugated
endomorphism formula derives from it. Native focused build (7688 jobs), all
15 linters on eight modules, axiom/API probes and trusted style checks pass.
The maintained Toeplitz/Fredholm donors carry the same refinements. Accepted
pins and mathematical target scopes are unchanged. Both are unmerged submissions;
no new accepted roadmap or local retirement credit is recorded. The previous
heads had green CI; the new sandboxed builds are running and review remains pending.

DKPS validation passes: focused build (7696 jobs), full default build (22356
jobs), Challenge (20252 jobs) and all 15 linters on five donor modules, without
warnings. Logs and the guarded description-update script are in the shared
campaign packet `waves/2026-11-24/`.

November 22 response follow-up for #44700: the host-posted import rebuttal was
accepted on ea0f92f; [the placement finding was withdrawn](https://github.com/TauCetiProject/TauCeti/pull/44700#discussion_r4659741843).
No further import reply is needed, and its posting script is now historical.
Current pushed head is `8e157bf28e2943a443f900072316a19c8c8c2b1a`. The new reuse/proof findings
are fixed: native product-map injectivity replaces both manual proofs; single
coordinates follow from the public finite expansion; quotient/remainder evaluation
uses the named Nat/Fin laws; the matrix-column defeq is documented. The general
`ContinuousLinearMap.IsFredholm.index_conj_prodMap` packages kernel/cokernel
instances once, so the opposite-shift index proof needs no local instance setup.
The helper covers topological additive modules over a nontrivially normed field
with continuous constant scalar multiplication, without completeness or carrier
dimension assumptions. It supports the same partial TOEP-T6 example, with no new
accepted roadmap credit.

Native focused build (7688 jobs), all 15 linters on eight affected modules, API
and axiom probes and seven-file source-style checks pass. The five changed DKPS
donor modules pass focused compilation (7696 jobs), all 15 linters, full default
build (22356 jobs) and Challenge (20252 jobs), without warnings. Existing accepted
pins are unchanged. The PR is open/mergeable; current-head CI and reviewer approval
remain pending. The response round noted a rubrics-checkout drift warning; that
evidence is retained without treating local tests as upstream approval.

Refresh only this PR description on the credentialed host with
`bash waves/2026-11-22/update-pr-descriptions.sh 44700`; it performs no builds,
pushes or comments. Earlier heads and import-reply instructions below are historical.


November 22 #44700 review follow-up: current pushed head `ea0f92f25783805b6bdf8d956c1dcfd287175ad3`
replaces the earlier `225fdc5014` repair. Canonical matrix coordinates and indexed
symbol/action laws replace seven redundant example specializations. The public
API now includes whole-symbol conversion, adjoint inclusion coordinates, arbitrary
basis-index evaluation, inverse quotient/remainder coordinates and the generic
full-block determinant transfer. The native synthesis signature is restored
without an extra DecidableEq parameter. Both the native branch and the maintained
DKPS donors preserve the opposite-shift determinant/winding/index and every
leading full-block singularity result. No acceptance credit is added.

Native focused compilation (7688 jobs), all 15 linters on seven affected modules,
API/axiom probes and six-file source-style/header checks pass. DKPS focused
compilation (7694 jobs), full default build (22354 jobs), Challenge (20252 jobs)
and all 15 linters on the four changed donor modules pass without warnings.
Inputs remain accepted TauCeti b7121f4d74, Mathlib 31ce06eaad and Lean v4.37.0-rc1.
Existing caches are reused; the host helper runs no builds.

Five requested import removals are applied. The direct Compression import in
Block/Toeplitz must remain: removing it makes the existing norm estimate fail
because its theorem is not re-exported by the remaining dependencies. The exact
failed/passing compiler evidence and an unposted, model-identified reply draft are
in waves/2026-11-22/pr44700 in the campaign checkout. The PR is open/mergeable;
upstream CI and reviewer approval remain pending. Earlier heads below are
historical snapshots.


November 22 late #30736 reuse follow-up: current pushed head `abb7666de3fb335d10bdefc8f1b892622a02422b`
replaces the first repair `32e13dca1f`. The new review confirms the earlier
duplication fixes and requests removal of one single-use wrapper. The public
Duhamel bound now exposes the generator difference norm directly; Yosida uses
that bound without yosidaFlow_difference. Focused build (6452 jobs), all 15
linters on all six affected modules, axiom/style checks pass. It remains open
and mergeable; new CI/reviewer approval is pending. The accepted DKPS mathematics
at `afed7c3cd` is unchanged by this unmerged PR-only cleanup.

## November 22 accepted spectral-block consumption and review repairs

**SA-E36–E40 are accepted and consumed.** TauCeti main integration
`391615e058611f8ea2939836b382f716e2095ca4` (#44695) supplies bounded spectral cuts,
their domain/graph laws, and the sharp vector spectral-gap inverse. It replays
accepted head `f42b581302`; later submission head `8f6ab22843` is not the accepted
proof snapshot. DKPS now pins accepted `b7121f4d7408c1a323335f3547e857b0b547369a`
(Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, Lean v4.37.0-rc1).

The native `spectralCut` and `spectralGapInverse` replace `specCutOp`, `gapInverse`,
the local truncation factory and their displaced proof engines. Both obsolete donor
modules are deleted; paper consumers use native graph/norm laws directly. The
paper-facing bounded truncation definition and genuine zero-centered cut
self-adjointness/projection-absorption laws remain. Arbitrary complete complex
Hilbert spaces, zero/nonseparable spaces and vector-measure gap hypotheses are
preserved. Original Jon Crall/Claude Opus 5, Kitware/Apache-2.0 attribution and
Adam Bornemann/Spectra reciprocal-cutoff ancestry remain explicit.

A second actual integration must be distinguished from the historical superseded
closure of #29129: `557acd65e46af69e3208452678c225b6d75141bf` replays its narrowed
head `0a85d596da`. It contributes six inverse-Cayley coordinate declarations,
a Nevanlinna bridge and module moves. It explicitly drops the duplicate PVM
construction. Independent #41596 remains the SA-E01 construction supplier. DKPS
retires `Cayley/Inverse.lean` and its local PVM factory, while retaining the genuine
`spectralPVM_def` bridge to the legacy Borel representation. This is partial
auxiliary contribution credit, not a second PVM construction or a claim that the
entire legacy Borel calculus has been consumed.

Independent Forgejo #1606, integration `d96626c4be077ab13dcc114d8d939eac61497e8c`,
supplies SA-C20–C24 and replaces native `unitaryConj` with generic `LinearPMap.conj`.
SA-C25–C28 retain the earlier #13871 completion/provenance credit. DKPS consumers now
use the canonical carrier and native inverse-conjugation law; two duplicate local
inverse-conjugation lemmas are retired. No DKPS proof descent is inferred for this
independent native refactor; genuine restriction/intertwining extras remain.

The two still-open submissions are repaired and pushed after merging the accepted
main pin: #30736 `32e13dca1f` shares the real/complex generator-convergence Cauchy
argument and handles all real times through the native comparison at time one;
#44700 `225fdc5014` uses native isometric synthesis, shared generic coordinate
bridges, public canonical conjugacy and native finite-section noninvertibility.
Both pass focused compilation, all 15 linters on six modules, scope/axiom/style
checks; live metadata confirms open and mergeable. Submission is not acceptance.
The Toeplitz refinements are maintained in the unmerged DKPS donor layer.

**Frontier:** no newly unclaimed, ready-to-port official target was established
by this selected refresh. SA-E35 is a mapping question against accepted PVM
additivity, not an automatic new proof obligation. SA-E25–E27/E43/E46 still await
#30736; SA-E44/E45 overlap open Forgejo #2123. Forgejo #2441 claims the bounded
pairwise π/2 Sylvester estimate supporting SSP-B16; the unbounded lift still needs
that supplier accepted. Generic conjugation adds no separate roadmap obligation
for our extra reducing-restriction transport identity. The expired intention
reserves nothing. The uncapped Forgejo scan (1103 open PRs, 23 pages) and targeted
GitHub checks support this selected frontier; they are not a fresh complete audit
of every roadmap item. No new duplicate PR is prepared.

Final DKPS validation: full default build (22354 jobs), Challenge (20252 jobs),
and the focused changed-consumer/Sylvester audit (7799 jobs) pass without warnings.
All 15 environment linters pass on the new/rewritten API modules. An additional
46-module sweep reports 18 findings in nine existing modules (retained explicit
instances, two field docstrings and one older simp-normal-form rule); its failed
raw audit and baseline source excerpts are preserved in the campaign packet.
This is not a claim that all existing DKPS module lint is clean. No paper scope
was narrowed, maintained gate weakened or linter disabled to clear that audit.

Current campaign evidence and metadata-only host command are in
`waves/2026-11-22/` in the campaign repository. Earlier dated entries below are
historical snapshots, superseded where this entry records new evidence.


November 21 reuse follow-up: #44695 is pushed at `8f6ab22843`, addressing
review 4653264201 on `0cbddd6893`. The projection fixed-vector argument now
directly applies `proj_apply_eq_self_iff`; the Cayley coordinate identity uses
`borelCalculus_restrict_id`. Public formulas and hypotheses are unchanged.
Focused build, all 15 linters, standard axioms, scope probes and style pass.
This is an unmerged proof-reuse repair, with no accepted coverage increase.


## November 21 repairs to all three open submissions

- **#44695**, `0cbddd6893`: merge accepted TauCeti main `b608709b45`; retain its
  expanded spectral-projection results and use canonical inverse-Cayley coordinate
  and pole-nullity APIs. Bounded spectral cuts and the vector-gap inverse remain
  new results. Focused build (6634 jobs), 15 linters, scope probes and style pass.
- **#30736**, `492bfff9bf`: expose the existing native `restrictScalars_exp`;
  derive one `norm_exp_smul_I_le` from bounded Stone unitarity and use it in both
  Duhamel and uniform-Cauchy arguments. Remove the private-definition import and
  `.eq_def` access. Focused build (6430 jobs), 15 linters on all three changed
  modules, standard-axiom reports and style pass. These new native helpers are
  unmerged; DKPS's accepted dependency pin has not been advanced to this branch.
- **#44700**, `7613d6348a`: the continuous diagonal symbol now converts directly
  to the native operator-valued L∞ symbol. Public simp lemmas expose its four
  entries and both coordinate shifts. The generic `Block/FiniteSection.lean`
  constructs matrices using native operator compression; a block-order basis
  enumeration/reindexing identifies them with native `finiteSection`. The
  example-only `sectionMatrix` and its forwarding entry name are removed.
  The determinant theorem uses the generic matrix and a shared kernel lemma.
  Exact original donor attribution is retained. Focused native build (7638 jobs),
  15 linters, standard axioms, scoped style, zero-block-size and reindexed native
  finite-section singularity probes pass. The same mathematics is maintained
  here; full default build and Challenge pass without warnings.

All three heads are pushed to Erotemic/TauCeti. Review findings are addressed in
source; fresh upstream CI and reviewer clearance remain separate. No accepted
roadmap count or third-party proof descent is inferred from these repairs.
The shared campaign's `waves/2026-11-21/` preserves review evidence and provides
host-only PR-description updates; those commands perform no Lean builds.

## November 20 prepared spectral-block port and new Toeplitz example

Submission update (November 21): both branches are open as
[#44695](https://github.com/TauCetiProject/TauCeti/pull/44695) and
[#44700](https://github.com/TauCetiProject/TauCeti/pull/44700). The earlier
Toeplitz README guard was cleared after reviewing roadmap `642398844a`;
these are submissions, not integrations.
The existing spectral-cut and vector-gap-inverse donors now have a compiled,
independent upstream branch, `port-sa-e36-e40-spectral-blocks`, head `f42b581302`.
It implements official SelfAdjointSpectralTheory SA-E36–E40 using the accepted
`LinearPMap.spectralPVM` and bounded integral. A shared graph-membership theorem
supplies actual domain membership and coordinate action; no second PVM or
unbounded spectral-integral carrier is added. Native code is in
`LinearPMap/ProjValMeasure/Bounded.lean`; the old owning PVM file moves unchanged
to `ProjValMeasure/Basic.lean`. The cut and gap ports stay together to avoid
duplicating their shared domain argument or stacking unmerged submissions.
Original donors are `SpectralCutOperator.lean`, supporting `SpectralMeasure.lean`,
and `SpectralGapInverse.lean` at DKPS `797408205`; preserve Jon Crall/Claude Opus 5,
Kitware Apache-2.0 and the latter's Adam Bornemann/Spectra reciprocal-cutoff ancestry.
This branch is prepared, not accepted; the existing local donor layer is not
claimed retired by an unmerged branch.

The new `ForTauCeti/Analysis/Fourier/Hardy/OppositeShifts.lean` proves the current
ToeplitzOperators Layer 6 §6.1 counterexample: the continuous symbol diag(z,z̄)
has determinant one and winding zero; its native block Toeplitz operator is
Fredholm of index zero but not invertible, and every pure finite block section
has determinant zero. Scalar entries connect the continuous matrix symbol to
the operator-valued L∞ symbol. This is new mathematics developed in this campaign,
not a claim that a corresponding DKPS theorem existed before this request.
It uses accepted scalar-shift and binary Fredholm-product APIs and does not
depend on open #42005 or #42772. It supplies only this worked example, not all
Toeplitz Layer 6 or the general finite-section stability theorem.

The new donor passed focused compilation, the full default build (22278 jobs),
and Challenge (20176 jobs), without warnings. The spectral branch's focused
build, 15 environment linters, standard-axiom checks, external exact-scope
probes and changed-source style pass. The shared campaign's November 20 packets
will carry the committed branches and host-only submission commands. No new
accepted roadmap credit or proof descent from unrelated contributors is inferred.

## November 20 whole-roadmap frontier clarification

The #30736 reuse follow-up is pushed at
`1dce4d7c82579feaf5ab0587909ee54f9163e733`, addressing review 4645435921.
The bounded Stone group supplies scalar restriction and unitary operator bounds;
the compact-time proof uses the native product-filter uniform-Cauchy comparison.
The redundant flow-norm lemma is removed. The scalar-restriction simplification
is also applied here in `SkewAdjointExponential.lean`, preserving every public
statement and the Spectra notices. This is an unmerged review repair, not new
accepted roadmap credit. Native focused build, environment linters, standard
axioms and changed-source style pass; the DKPS full build (22006 jobs) and
Challenge (20176 jobs) also pass without warnings.

The shared campaign's `docs/OPERATOR_THEORY_FRONTIER_2026_11_20.md` compares
accepted TauCeti `8794ab329bb60340fa690a2902cf995f0571721b` with roadmap main
`db6a5779878bcc57a942c5c3cb8ee15c6ec57f85`. The historical 740/899 accepted
atomic claims exclude the newer UnboundedOperators roadmap and do not measure
the expanded Toeplitz programme. Unmapped rows are not all missing mathematics.

Existing DKPS spectral cuts (`SpectralCutOperator.lean` and supporting
`SpectralMeasure.lean`, SA-E36–E37) and vector gap inversion
(`SpectralGapInverse.lean`, SA-E38–E40) are candidates for native-PVM ports;
no submission or new integration is claimed. Preserve the gap inverse's
Spectra ancestry. SA-E09/E10 are already in open
[Forgejo #1964](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1964),
and SA-E44/E45 in open
[#2123](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/2123).
These overlap DKPS-developed topics; direct proof descent has not been audited.
They are pending work by other contributors, not accepted contributions.
Our [#29129](https://github.com/TauCetiProject/TauCeti/pull/29129) is now confirmed
closed as superseded by accepted #41596; it did not integrate.

Additional accepted suppliers on the pinned main are chrisflav's
[#42114](https://github.com/TauCetiProject/TauCeti/pull/42114), integration
`a2b67ea6712e1b6d8e50830aaedb776b5cace143`, maximal Lp multiplication domains,
closedness, cores, adjoints, reciprocal resolvents and essential-range spectrum;
and [#40967](https://github.com/TauCetiProject/TauCeti/pull/40967), integration
`477cccbcbf8f5ea242da7ff1914c6e102427821f`, Hilbert dimension/unitary
classification. Native owners are `MeasureTheory.Lp.maximalMultiplication`
(`MaximalMultiplication/Basic.lean`, `Spectrum.lean`) and `TauCeti.hilbertDim`
(`HilbertBasis/Dimension.lean`). This is supplier registration, not whole UO-A07/
A08 completion or a DKPS proof-authorship claim. No direct DKPS descent or
displaced local counterpart is established here. Full cyclic/calculus
comparisons remain separate. No Lean code or dependency pin changed in this audit.

**Status: intentionally incomplete provenance audit; latest selected supplier/frontier update 2026-11-20.** This is a
maintained *provenance and results* record, not a PR action queue, a theorem
census, or a claim of exclusive mathematical authorship. Its purpose is to make
it possible to say exactly which results in TauCeti benefited from the Kitware
DKPS formalization, what the relationship was, and which connections remain
uninvestigated. The census is about mathematics and formal proofs, not just the
person who opened a PR.

The [November 16 audit](#november-16-accepted-main-operator-roadmap-and-proof-lineage-audit)
records accepted integrations and proof lineage. The
[consumption checkpoint](#november-16-consume-the-accepted-quarter-angle-diagonal-and-closed-ball-apis)
advances DKPS to that accepted main and retires the three identified duplicates.

## Evidence and attribution rules

A contribution may be **ported** (proof/declaration adapted from this repository),
**developed from** (a new upstream proof built on a construction or result first
formalized here), **campaign-associated** (submitted in the DKPS port effort but
exact derivation not established), or **independently developed** (the same
roadmap topic was solved without using the donor implementation). Also record
**roadmap implemented by others**: accepted implementations of DKPS-derived
roadmap items count in this ledger as roadmap contributions, even when their
proofs were independently written. The user reaffirmed this accounting boundary
on 2026-11-02: these roadmap items originated in DKPS and this repository.
Keep the roadmap origin and the upstream implementer visible separately. Do not collapse
these relationships into one number. In particular:

- An explicit donor path or provenance statement in a PR body is evidence of a
  *claimed source relationship*, not proof of line-by-line identity. Check its
  final accepted diff against the original source before classifying an exact
  proof as copied, adapted, specialized, generalized, or newly proved.
- A roadmap node shared by DKPS and TauCeti is **not** evidence of proof descent.
  An independent author may prove the same mathematical result or build a
  stronger abstraction. Do not retroactively attribute independent work to DKPS.
- Keep layered ancestry: some DKPS PVM results were themselves adapted from
  Adam Bornemann's Spectra development. Preserve that contribution, license,
  and the precise transformation as the result moves upstream.
- Distinguish **submitted**, **Bors-marked closed**, and **verified on main**.
  TauCeti's Bors workflow can leave GitHub API fields `merged=false` even when
  the PR has a `[Merged by Bors]` title. A Bors title is evidence of integration;
  inspect the accepted main commit/file when making a definitive on-main claim.
  Conversely, ordinary `closed` does not imply accepted.
- Record the precise statement and hypothesis scope, not an entire roadmap
  milestone if the PR delivered only one piece. A replacement that cites DKPS
  but is deliberately re-proved against new abstractions is not an unchanged port.

**Evidence codes in the tables:** `D` = the PR text explicitly attributes a
port/adaptation or donor source; `C` = campaign/roadmap relationship is recorded,
but mathematical descent is not independently audited; `I` = independent or
explicitly not adapted from DKPS. `M13` = the main-file integration was checked
in the October 13 campaign audit; `M21` = the named accepted declaration
was located on TauCeti `main` on October 21 (not a final-diff/commit audit);
`M22` = the named declaration was checked in the pinned 2026-10-22 TauCeti tree;
`M25` = the accepted commit and donor statements were compared on October 25;
`B` = presently Bors-marked closed, but the
accepted diff has not yet been compared declaration-by-declaration in this
census. Evidence is as of 2026-10-21 unless a dated source is given; see the current [consumption review](upstream-consumption-review-2026-10-22.md).

**Latest integration (November 5 UTC):** [#20359](https://github.com/TauCetiProject/TauCeti/pull/20359)
(two-sided exponential decay, SSP-A16) is accepted at
`85f3eb5579df5ca44ba8cd0921d614b41ab72174`, now the TauCeti dependency pin.
This follows the consumed #26821/#26823/#26824 APIs. The historical November 4
open-PR snapshots below retain their dates; #20359 is no longer pending.
See the final integration section for exact signatures, ancestry and validation.

## Historical submitted-campaign snapshot — 2026-11-03T02:00:51Z

At that observation time the complete Erotemic open-PR search returned five
PRs. This table is historical: #26824 has since landed and is consumed below. Details and REST review/check evidence
are committed in `tauceti-dkps-campaign/proof/campaign/` and the existing
`waves/2026-11-02/` census; other historical observations retain their dates.

| Open PR | Mathematical scope | Current HEAD | Observation |
| --- | --- | --- | --- |
| [#20359](https://github.com/TauCetiProject/TauCeti/pull/20359) | SSP-A16 | `8e0e29ab74e5d5f1e6929951a5f4f6a5f952ed48` | Build successful; ten rubrics approved at this HEAD; still open. |
| [#26821](https://github.com/TauCetiProject/TauCeti/pull/26821) | SSP-C31 prerequisite only | `339f5b641484cb54b98bf4af0b7c0e199f5e494d` | Build queued; earlier reuse/placement/naming findings repaired in code; current-head re-review pending. Description is synchronized. |
| [#26822](https://github.com/TauCetiProject/TauCeti/pull/26822) | SSP-C28/C29 | `af618df07e144de2386ed4e7b744526269d211c4` | Upstream sandboxed build and build status failed; no rubric scoreboard captured. Local focused validation is separate. |
| [#26823](https://github.com/TauCetiProject/TauCeti/pull/26823) | SSP-D19 left orientation | `8af8fb271a5ab7acde93bf1ad9806bd0de4dc636` | Upstream sandboxed build in progress; no rubric scoreboard captured. |
| [#26824](https://github.com/TauCetiProject/TauCeti/pull/26824) | SSP-D16 arbitrary frames | `8e38c87a53ba48b098477b0986fbef4a3bbb24bc` | Build successful; all ten rubrics approved at this HEAD; still open. Saved finite-index description clarification is not synchronized. |

The seven earlier approvals on #26821 were for its pre-repair head, not current
approval. The current #26824 scoreboard explicitly reviews its repaired head.
Local build evidence does not override #26822's observed upstream failure.
The #26821 description is synchronized; #26824's saved index-generalization
clarification still needs its host description-update command. All four wave
commits use `joncrall <erotemic@gmail.com>` and preserve model co-author trailers.

SSP-C23 and SSP-C27 are accepted implementations of DKPS-derived roadmap items
by other contributors (#24932 and #25082), with integration ancestry checked
against main `caaed55334360ea2b92d4549e580c4bbcef41c59`. #19242 is closed
unmerged. Proof descent and roadmap delivery remain separate classifications.

The November 4 UTC wave below prepares independent D17, D18 and complex C31
branches using accepted #26824/#26821. They await the host's final live preflight
and PR creation; the real C31 branch remains separate work. B05 → E01 → E35
still needs the representation PVM. External open #26244 is
partial SA-B59 polarization/Borel-operator work, not an accepted PVM or a new
DKPS port obligation. B16's cited donor does not have the full pairwise scope;
B12 retains its specification conflict; Gram aliases add no missing theorem.
The 899-item intention inventory is not claimed exhaustively solved or audited.
DKPS dependency pins remain unchanged; this update runs no Lean builds.

## Intention #776: scope, explicit references, and comparison discipline

[OperatorTheory integration intention #776](https://github.com/TauCetiProject/TauCetiRoadmap/issues/776)
was read directly on 2026-10-21, along with its claim discussion. It
specifically proposes integrating **already-formalized, source-backed DKPS
mathematics** into eight TauCeti roadmaps; it does **not** claim ownership
of those whole roadmaps or of independently completed results. The intention
explicitly names three initial DKPS ports—[#13329](https://github.com/TauCetiProject/TauCeti/pull/13329),
[#13331](https://github.com/TauCetiProject/TauCeti/pull/13331),
and [#13333](https://github.com/TauCetiProject/TauCeti/pull/13333)—and
explicitly excludes the independently undertaken Gram-rigidity
[#13247](https://github.com/TauCetiProject/TauCeti/pull/13247) and
eigenvector-cross-term [#13380](https://github.com/TauCetiProject/TauCeti/pull/13380).
These five references are *in the issue body*; later PRs must be linked by
independent PR-body/accepted-source evidence, not described as individually
listed in the original intention.

The eight claimed areas and the maintained donor-topic mapping
([`roadmap-topic-map.md`](roadmap-topic-map.md)) are:

| Roadmap within intention #776 | DKPS topics | Representative PRs in this census (not a claim that all are direct ports) |
| --- | --- | --- |
| PolarDecomposition | T01–T03 | #13329, #13333, #13599: DKPS ports; #16127, #16450: independent implementations |
| OrthogonalGeometry | T26 | #13247: independent Gram rigidity; #13980: canonical reducing/projection API refinement |
| Majorization | T05, T07 | #14241: adapted rectangular UI seminorms; #14026, #14102, #14197: independently developed results |
| PrincipalAngles | T04, T06, T08 | #15983: equal-rank projection-gap identity; #15340: independent overlap operator; compare donor proofs |
| OperatorIdeals | T09–T11 | #13866: DKPS-derived approximation-number results; #14501, #14589, #16010: independently proved overlap |
| SelfAdjointSpectralTheory | T13, T14, T15a–T15c | #17527, #18917, #19000: adapted foundations; #19145: new variation bound on that foundation |
| SpectralSubspacePerturbation | T12, T16–T18 | #19252, #19229: DKPS-related; #16545: canonical sine-theta prerequisite built upstream |
| MatrixSpectralStatistics | T19–T21 | #13331, #13475: adapted results; #15360, #15962, #16322: independent overlapping developments |

*The topic codes are donor ownership/grouping metadata, not a claim that
every numbered milestone has been upstreamed.* Intention #776 is a
**starting source boundary**, not a closed list of PRs; the historical
campaign tracker and accepted main tree provide subsequent evidence.

## A. PRs with explicit DKPS origin and Bors integration evidence

These are **contributions we can reasonably describe as originating in or
adapted from the DKPS formalization**, subject to the scope and proof-diff audit
still needed. The PR links contain the first layer of provenance. `M13` is
historical evidence of main-file presence, not a claim that today's source is
byte-identical.

| TauCeti PR | Result or roadmap slice actually contributed | Donor/source relationship in PR | Evidence |
| --- | --- | --- | --- |
| [#13329](https://github.com/TauCetiProject/TauCeti/pull/13329) | PD-A08/A09: square-root displacement estimates | `ForTauCeti/Analysis/SpecialFunctions/Sqrt.lean`; proof origins specified | D, M13 |
| [#13331](https://github.com/TauCetiProject/TauCeti/pull/13331) | MSS-B03: matrix entrywise/operator bound | DKPS matrix and `PiL2` estimates, with source named | D, M13 |
| [#13333](https://github.com/TauCetiProject/TauCeti/pull/13333) | PD-A02–A06: orthonormal subfamily spans | `ForTauCeti/Analysis/InnerProductSpace/BasisSpan.lean` | D, M13 |
| [#13475](https://github.com/TauCetiProject/TauCeti/pull/13475) | MSS-A08: exact-rank factorization uniqueness | `ForTauCeti/LinearAlgebra/Matrix/RankFactorization.lean` | D, B |
| [#13599](https://github.com/TauCetiProject/TauCeti/pull/13599) | PD-A50–A53: Courant–Fischer and Weyl | `ForTauCeti/Analysis/InnerProductSpace/CourantFischer.lean`; developed locally on Mathlib, then adapted upstream | D, M13; [28 October donor/accepted-proof comparison](../../papers/dk_formalization_journal/COURANT_FISCHER_LINEAGE_AUDIT.md) |
| [#13866](https://github.com/TauCetiProject/TauCeti/pull/13866) | OI: approximation-number equivalence/isometric invariance | DKPS approximation-number results; cites an exact donor commit/path | D, B |
| [#13869](https://github.com/TauCetiProject/TauCeti/pull/13869) | SA: Stone generator/commutant with C0-groups | Adapted Kitware DKPS partial-operator/group infrastructure | D, B |
| [#13871](https://github.com/TauCetiProject/TauCeti/pull/13871) | SA: closed partial operators, graphs and form bounds | Adapted DKPS `LinearPMap` foundations; some Spectra ancestry | D, B |
| [#13872](https://github.com/TauCetiProject/TauCeti/pull/13872) | SA-D30: C-star spectral-gap inverse **only** | Adapted DKPS `ForMathlib/.../SelfAdjointGapInverse.lean`, not full unbounded resolvents | D, M13 |
| [#13874](https://github.com/TauCetiProject/TauCeti/pull/13874) | SSP-C25/C26/C30: per-eigenvector double-angle estimates | `ForTauCeti/Analysis/InnerProductSpace/DoubleAngle/Vector.lean` | D, B |
| [#13875](https://github.com/TauCetiProject/TauCeti/pull/13875) | MSS-B16–B19: probability/convergence-in-measure support | DKPS measure-theory support; not the full matrix spectral-statistics topic | D, M13 |
| [#14241](https://github.com/TauCetiProject/TauCeti/pull/14241) | MAJ/OI: rectangular unitarily invariant seminorms, orbit certificates and zero extension | PR explicitly adapts `ForTauCeti/.../UnitarilyInvariantSeminorm/Basic.lean` and `ZeroExtension.lean` to canonical API | D, B |
| [#17527](https://github.com/TauCetiProject/TauCeti/pull/17527) | SA-B14–B23: abstract projection-valued measures | DKPS `ProjValMeasure/Basic.lean`, itself adapted from Spectra | D, B |
| [#18895](https://github.com/TauCetiProject/TauCeti/pull/18895) | SA-B24: countable orthogonal PVM splitting | Generalized DKPS proof from real Borel sets to arbitrary measurable spaces | D, B |
| [#18904](https://github.com/TauCetiProject/TauCeti/pull/18904) | SA-B04: polarized diagonal spectral pairing | DKPS `BorelCalculus/Polarization.lean` | D, B |
| [#18907](https://github.com/TauCetiProject/TauCeti/pull/18907) | SA-B02: simultaneous continuous approximation | DKPS `BorelCalculus/Polarization.lean` / related approximation infrastructure | D, B |
| [#18915](https://github.com/TauCetiProject/TauCeti/pull/18915) | SA-E28: self-adjoint `LinearPMap` maximality | DKPS `LinearPMap/SelfAdjointMaximal.lean` | D, B |
| [#18917](https://github.com/TauCetiProject/TauCeti/pull/18917) | SA-C66–C72: domain-aware Sylvester | DKPS `LinearPMap/Sylvester.lean` | D, B |
| [#18918](https://github.com/TauCetiProject/TauCeti/pull/18918) | SA-C62–C65: real spectral-set separation | DKPS `LinearPMap/Closed.lean`, adapted to canonical spectrum | D, B |
| [#18935](https://github.com/TauCetiProject/TauCeti/pull/18935) | SA-E41: reassembly of block lower bounds | DKPS block lower-bound mathematics, refactored for upstream | D, B |
| [#18937](https://github.com/TauCetiProject/TauCeti/pull/18937) | SA-D13: closed/measurable real spectrum | DKPS `LinearPMap/ResolventOpen.lean`; canonical upstream spectrum reused | D, B |
| [#18946](https://github.com/TauCetiProject/TauCeti/pull/18946) | SSP-D06: Hermitian dilation | Adapted from DKPS rectangular-operator formalization | D, B |
| [#18947](https://github.com/TauCetiProject/TauCeti/pull/18947) | SSP-S01: internal point-spectrum gap | Adapted from DKPS point-spectral-gap result | D, B |
| [#18985](https://github.com/TauCetiProject/TauCeti/pull/18985) | SSP-D02: directed Frobenius sine | DKPS `SinTheta/Frobenius.lean` | D, B |
| [#18991](https://github.com/TauCetiProject/TauCeti/pull/18991) | SSP-D04/D05: left/right singular subspaces | Adapted from DKPS singular-subspace results | D, B |
| [#19000](https://github.com/TauCetiProject/TauCeti/pull/19000) | SA-B40/B41: polarized PVM complex measures | Adapted from DKPS polarized PVM development | D, B |
| [#19005](https://github.com/TauCetiProject/TauCeti/pull/19005) | SA-B49: PVM almost-everywhere/null-set filter | Adapted from Kitware DKPS PVM measure theory | D, B |
| [#19229](https://github.com/TauCetiProject/TauCeti/pull/19229) | SSP-D12: singular-subspace Gram perturbation | Adapted from DKPS singular-subspace perturbation theory | D, M21 |
| [#19252](https://github.com/TauCetiProject/TauCeti/pull/19252) | SSP-C20: equal-rank spectral projector bound | Based on maintained DKPS projection/perturbation proof | D, M21 |
| [#19268](https://github.com/TauCetiProject/TauCeti/pull/19268) | SSP-C19: canonical spectral-subspace residual sine bound | Adapted from `ForTauCeti/.../SinTheta/DirectedBounds.lean` and `.../Spectral/Subspace.lean`; the accepted module names both donor sources | D, M21 |
| [#18942](https://github.com/TauCetiProject/TauCeti/pull/18942) | SSP-D01: eigenfamilies, ordered eigenframes and corresponding eigenblocks | Adapted from `ForTauCeti/Analysis/InnerProductSpace/Spectral/EigenFrame.lean`; gap-separated span/canonical-block results were **not** part of the accepted PR | D, M22 |
| [#19299](https://github.com/TauCetiProject/TauCeti/pull/19299) | SSP-C27 rectangular Gram prerequisites and scalar double-angle identities | Adapted from DKPS `DoubleAngle/Gram.lean` and the isometry-adjoint helper in `RectangularSingularValues.lean`; not the full perturbation inequality | D, M25 |

*This table is not a claim that all these PRs merged through GitHub's native merge
API or that all their final declarations have been rechecked on current main.*
The October 13 source audit independently established the six `M13` cases;
other rows rely on the PR provenance text and Bors integration label unless
explicitly marked `M21`. The `M21` rows are #19229, #19252, and #19268: the
named `SingularSubspace/Perturbation.lean`, `Projection/SpectralPerturbation.lean`,
and `UnitarilyInvariantSeminorm/SinTheta/Spectral.lean` declarations were found
on TauCeti main. The PR provenance identifies the DKPS donor modules; final
proof descent remains subject to a declaration-level diff audit. The `M22`
row #18942 was checked in the pinned `773bcb657352235c6348ff45be9b7f19f147c19e`
tree after Bors closed the PR on October 22; its final proof descent has not
been audited line by line.

### October 25: accepted rectangular Gram prerequisites

PR #19299 is present on accepted main as
`69cd1ab4dcfbb6676e344f3f193e63473eab5a3d`, included in the new dependency
revision `efded067c28ffca3483fd731674eb13b42543fbb`. The accepted source
preserves the Kitware/DKPS provenance and generalizes several isometry-block
hypotheses. This establishes an explicit proof adaptation, not ownership of
all of SSP-C27.

The local retirement patch removes these ten donor declarations without aliases:

- `TauCeti.sin_two_mul_arcsin`, `TauCeti.sin_two_mul_arcsin_sq`;
- `TauCeti.gram_comp_of_gram_eq_id_sub`, `TauCeti.gram_two_smul_comp`,
  `TauCeti.gram_two_smul_comp_apply_of_eigenvector`;
- `TauCeti.gram_isometryBlock_eq_id_sub`,
  `TauCeti.adjoint_comp_isometryBlock_eq_zero`,
  `TauCeti.adjoint_reflection_comp_isometryBlock`,
  `TauCeti.gram_adjoint_reflection_comp_isometryBlock`;
- `TauCeti.LinearIsometry.adjoint_apply_apply`.

Their accepted owners are `Real`, `LinearMap`, and `LinearIsometry`, in
`TauCeti/Analysis/SpecialFunctions/Trigonometric/Arcsin.lean`,
`TauCeti/Analysis/InnerProductSpace/Adjoint.lean`,
`TauCeti/Analysis/InnerProductSpace/PartialIsometry.lean`, and
`TauCeti/Analysis/InnerProductSpace/DoubleAngle/Gram.lean`.
The two maintained scalar consumers use `Real.sin_two_mul_arcsin_sq`
directly. The ambient projector theorem `TauCeti.gram_sinTwoAngleOperator`
remains an unmerged donor result; it is not discarded with the accepted
rectangular prerequisites. The retirement and its consumers passed the full
default build together with the module migration on October 25, with
warnings treated as errors (21,039 jobs).

### Previously open submissions with subsequently verified integration

These supersede their old October 21 open-state observations; no successful
mathematics checkpoint was re-audited for this status reconciliation.

| PR | Accepted contribution and scope limit | Existing main evidence |
| --- | --- | --- |
| #18927 | SA-E32–E34 grid cells, not the unbounded PVM | `3bd7882f07072fe6918ca2a50175cbca678f07de` |
| #19277 | SSP-C09/C10 reduced extensions, not the full C23 sine bound | `ca1eac22f582487d71706084aee719436b098186` |
| #19329 | Tangent representative/singular values; residual inequalities remain #26822 | `3c5f90168962d9621de78324b9bbf1ce3fe3f383` |
| #19338 | D19 right orientation; left orientation remains #26823 | `1e77c6499fb5e9f35cb57611638b25c3de9ce0b6` |

## B. DKPS-origin submissions without established upstream integration

These are relevant to the contribution history, but are **not** counted as
accepted results. Most states below were checked against the TauCeti PR pages on 2026-10-21
and were not copied from older October 13/19 campaign snapshots. The
SSP-D01 #18942 row moved to the accepted section after its October 22 merge. Closed-without-Bors
includes proposals later superseded by independent upstream mathematics or
closed for roadmap scope; such a proposal is still a historical contribution
attempt, not an accepted TauCeti theorem.

| PRs | Topic / disposition to investigate | 2026-10-21 status |
| --- | --- | --- |
| [#13861](https://github.com/TauCetiProject/TauCeti/pull/13861), [#13862](https://github.com/TauCetiProject/TauCeti/pull/13862), [#13863](https://github.com/TauCetiProject/TauCeti/pull/13863) | Polar functional calculus, partial isometries, singular-system proposal; independent/canonical implementations overtook portions | Closed, no Bors label |
| [#13864](https://github.com/TauCetiProject/TauCeti/pull/13864) | Orthogonal geometry and reducing subspaces; check which local declarations were subsequently accepted elsewhere | Closed, no Bors label |
| [#13865](https://github.com/TauCetiProject/TauCeti/pull/13865) | Local majorization/gauges; overlaps independently integrated #14102/#14197/#14662 | Closed, no Bors label |
| [#13867](https://github.com/TauCetiProject/TauCeti/pull/13867) | Operator ideals and Schatten family proposal | Closed, no Bors label |
| [#13868](https://github.com/TauCetiProject/TauCeti/pull/13868) | Haagerup–Zsidó Fourier/Sylvester kernel proposal | Closed, no Bors label |
| [#13870](https://github.com/TauCetiProject/TauCeti/pull/13870) | Borel calculus / PVM proposal; compare with later smaller accepted PVM ports | Closed, no Bors label |
| [#13873](https://github.com/TauCetiProject/TauCeti/pull/13873) | Sylvester / Rosenblum operator proposal | Closed, no Bors label |
| [#13876](https://github.com/TauCetiProject/TauCeti/pull/13876) | Matrix moments, centered scatter, concentration support | Closed, no Bors label |
| [#13877](https://github.com/TauCetiProject/TauCeti/pull/13877), [#13878](https://github.com/TauCetiProject/TauCeti/pull/13878) | Berge approximation / RCLike transport (outside original issue #776 scope) | Closed, no Bors label; `#13878` precise proof descent unverified |
| [#13879](https://github.com/TauCetiProject/TauCeti/pull/13879), [#13880](https://github.com/TauCetiProject/TauCeti/pull/13880), [#13881](https://github.com/TauCetiProject/TauCeti/pull/13881), [#13882](https://github.com/TauCetiProject/TauCeti/pull/13882) | Compact-spectrum classification, L2 transport, separable spectral multiplicity, fourth-order/PDE work; all need new roadmap/declaration audit | Closed, no Bors label |
| [#16156](https://github.com/TauCetiProject/TauCeti/pull/16156) | PD-B41/B43 Gram-defect near-isometry proposal; refactored to consume independent #16127 | Closed, no Bors label |
| [#16293](https://github.com/TauCetiProject/TauCeti/pull/16293) | MSS-B11–B13 Hermitian threshold-projector proposal citing DKPS source | Closed, no Bors label; acceptance not established |
| [#19009](https://github.com/TauCetiProject/TauCeti/pull/19009) | SA-B42 older variation attempt; explicitly replaced by #19145 | Closed, no Bors label |
| [#19242](https://github.com/TauCetiProject/TauCeti/pull/19242) | SSP-C23 pairwise pi/2 | Closed by the user on 2026-11-02 after the exact endpoint and invariant-subspace Sylvester bound landed through #24932; not an integration of this submission |
| [#20359](https://github.com/TauCetiProject/TauCeti/pull/20359) | SSP-A16 two-sided exponential decay; adapted from historical `ForTauCeti/Analysis/Fourier/ExponentialAbs.lean` (Jon Crall, GPT 5.6 High; Kitware 2026, Apache-2.0) | Open; repair pushed as `8e0e29ab74` on 2026-11-02; moves the complex estimate to `SpecialFunctions/Exp/Decay.lean`; real estimate remains in `SpecialFunctions/Pow/Real.lean` |

The 2026-11-02 PR repair review compared #19242 with current upstream main
`37f5e9dce5ac83d2825198ac72d7f5d64eb26c85`, rather than the pinned dependency.
The Bors integration of [#24932](https://github.com/TauCetiProject/TauCeti/pull/24932)
is present there as `e87be712e119978b7802ab9f8820d7e727d8264c` (2026-11-01).
Its `TauCeti.UnitarilyInvariantSeminorm.mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub`
has the same finite-dimensional `RCLike`, square unitarily invariant seminorm,
invariant-subspace and pairwise-separation scope as the #19242 endpoint. Its
`mul_map_le_pi_div_two_mul_map_sylvester_apply_of_mem` uses reduced extensions on
orthogonal complements, whereas #19242 used compressed blocks and zero extension.
The integration cites Bhatia–Davis–McIntosh and Bhatia; no DKPS proof descent is
established by the inspected integration or review. Count #24932 as an accepted
implementation by another contributor of our
DKPS-derived SSP-C23 roadmap item. Record separate proof implementations,
not an accepted #19242 submission or accepted compression API. The redundant PR
was closed without pushing a conflict resolution or promoting its unused helpers.
This observation does not advance the DKPS dependency pin or reclassify the completed
consumption at that pin.

### Source-backed wave submitted on 2026-11-02

These are committed, locally validated branches now submitted as #26821–#26824, **not accepted integrations**.
The host-run packets and submission commands live in
`/home/joncrall/code/tauceti-dkps-campaign/waves/2026-11-02/`; each includes an
incremental Git bundle, source patch, proposed body, SHA-bound source review and
successful compiler/style logs. The existing campaign preflight is run on the
host with its live `gh` credentials before PR creation. Current PR numbers and statuses are in the table above.
Both branches independently start from accepted main
`37f5e9dce5ac83d2825198ac72d7f5d64eb26c85` (Lean v4.36.0-rc2, Mathlib
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e`); neither changes the DKPS pin.

| Target and branch commit | Original donor and final declaration(s) | Scope and descent |
| --- | --- | --- |
| SSP-D19 left orientation, `5e7e4d2b2feee29968641a2c4db0b80951b1d501`, branch `port-ssp-d19-left-population-gap` | DKPS `4138aafdf:YuWangSamworth2015/YuWangSamworth2015/Rectangular/Theorem4.lean`, `yuWangSamworth_leftSingularSubspace_le` and its operator-norm form → `LinearMap.sq_mul_sum_sum_norm_inner_self_comp_adjoint_eigenvectorBasis_sq_le_four_mul_card_mul_sq` in `YuWangSamworth/SingularVectors.lean` | Adapted by target-Gram duality into the exact squared overlap formulation required by D19. Finite-dimensional `RCLike`, independent source/target, arbitrary finite index block, population-only gap, zero gap and zero-dimensional source allowed. The complete target-Gram eigenbases include kernels; this does not confuse them with zero-valued singular vectors. Source authors Jon Crall / GPT 5.6 High, Kitware 2026, Apache-2.0. Focused build: 5839 jobs, no warnings. |
| SSP-D16 arbitrary frames, `8e38c87a53ba48b098477b0986fbef4a3bbb24bc`, branch `port-ssp-d16-arbitrary-eigenframes` | DKPS `4138aafdf:ForTauCeti/Analysis/InnerProductSpace/Spectral/EigenFrame.lean` and `YuWangSamworth2015/YuWangSamworth2015/Core/{Residual,Statistics}.lean`: `span_eq_spanIndices`, `sum_sq_norm_apply_orthonormal_le`, `frameResidual_eq`, `sum_sq_norm_frameResidual_le`, `sum_sq_norm_frameResidual_le_of_opNorm`, `yuWangSamworth_sinTheta_frame_le` → `LinearMap.IsSymmetric.IsOrderedEigenframe.span_eq_spanIndices`, `LinearMap.sum_sq_norm_apply_orthonormal_le`, `LinearMap.IsSymmetric.{frameResidual_eq,sum_sq_norm_frameResidual_le,sum_sq_norm_frameResidual_le_of_opNorm,sinThetaFrobenius_orderedEigenframe_le}` | Adapted to the native eigenframe, Weyl, Hoffman–Wielandt and projection interfaces. Generic compression is generalized to arbitrary rectangular maps, without symmetry or a finite-dimensional target, through native basis extension. The endpoint allows arbitrary sample eigenframes inside repeated eigenspaces and keeps the operator/Frobenius minimum; the accepted canonical-eigenbasis theorem now derives from it. No sample gap, nonzero rank, separate frame representation or unmerged dependency. Source headers: Jon Crall, Claude Opus 5, GPT-6 and GPT 5.6 High as applicable; Kitware 2026, Apache-2.0. Focused build: 5995 jobs, no warnings. |

Two further independent packets were prepared against accepted main
`1a1975037a2bb0a6ee3a1ffdb5a9d1089266b905` with the same Lean/Mathlib pins. Both
branches are pushed to the Erotemic fork; neither is an upstream integration.
The host submitted the PRs after its live overlap/metadata gate using
`bash waves/2026-11-02/submit.sh --item next --submit`. It reuses the exact-HEAD
VM build evidence and runs no Lake commands.

| Target and branch commit | Original donor and final declaration(s) | Scope and descent |
| --- | --- | --- |
| SSP-C28/C29, `af618df07e144de2386ed4e7b744526269d211c4`, `port-ssp-c28-c29-ritz-tangent` | `aec34fb9a:DavisKahan/FiniteDimensional/TanTheta/RitzResidual.lean`, `isTransverse_of_tanThetaIntervalGap`, `orthonormal_tanThetaResidualWitness`, `tanThetaResidualWitness_scalar`, `kyFan_tanTheta0_ritzResidual_le`, `tanTheta0_ritzResidual_le` and both rank-specific paper statements → `Submodule.directedProjectionGap_lt_one_of_pointSpectrumIn_compression` and `TauCeti.UnitarilyInvariantSeminorm.mul_map_tanThetaMap_le_map_ritzResidual` in `UnitarilyInvariantSeminorm/SinTheta/RitzTangent.lean` | Explicit witness/scalar/Ky Fan proof adaptation; Jon Crall / GPT 5.6 High, Kitware 2026 Apache-2.0, Davis–Kahan (1970) equation (6.6). Uses native tangent, principal-angle, point-spectrum/form-bound, Galerkin and Fan-dominance APIs. Finite-dimensional `RCLike`, every rectangular UI seminorm, no rank comparison, nonzero rank, extra completeness or `β ≤ α` assumption. The spectral gap proves exclusion of poles. Focused build: 5783 jobs, no warnings; full header/text style passed. |
| SSP-C31 prerequisite, `339f5b641484cb54b98bf4af0b7c0e199f5e494d`, `port-ssp-c31-coercive-unit` | `aec34fb9a:ForTauCeti/Analysis/InnerProductSpace/CoerciveUnit.lean`, `norm_smul_le_norm_apply_of_coercive` and `isUnit_of_coercive`; `DavisKahan/InfiniteDimensional/TanTwoTheta/QuarterAcuteFormGap.lean`, `spectrum_re_lower_of_coercive` → `ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive`, `isUnit_of_coercive`, `le_re_of_mem_spectrum_of_coercive` in `InnerProductSpace/Coercive.lean` | The operator inverse directly applies native `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` from Mathlib `Positive`; the spectral shift argument is adapted. Source authors Jon Crall / Claude Fable 5 and Jon Crall / OpenAI GPT-5.6 Thinking / Claude Opus 5 respectively; Kitware 2026 Apache-2.0. Arbitrary Hilbert dimensions, real/complex scalars, no self-adjointness. Norm control needs neither positive constant nor completeness; the complex spectral half-plane bound permits any real constant. Direct source calls in the reflected centered operator and Lyapunov step establish the prerequisite relation. Focused build: 5511 jobs, no warnings; full header/text style passed. This does not complete C31. |

C31's quarter-acute proof must wait for the coercivity prerequisite to land;
no dependent PR is stacked. D17/D18 similarly wait for D16. The SA-B05 → E01 →
E35 path needs the canonical PVM representation (SA-B59), and PA-B01/B02 Gram
aliases do not supply missing mathematics. B16's historical donor citation is
an interval/exterior form-gap theorem, not the full domain-aware pairwise
`π/2` endpoint, so it is not packaged as a claimed B16 completion.

Current-main comparison also found SSP-C27 delivered through
[#25082](https://github.com/TauCetiProject/TauCeti/pull/25082), commit `1f807372ce`:
`TauCeti.UnitarilyInvariantSeminorm.mul_map_sinTwoAngleOperator_le_two_mul_map_sub`
has the roadmap's finite-dimensional `RCLike`, two-block quadratic-form gap and
arbitrary square unitarily invariant seminorm scope. Count this as delivery of
our DKPS-derived roadmap item by another contributor; direct donor proof descent
is not established by this comparison. Do not prepare a duplicate port. D17/D18
can consume the arbitrary-frame prerequisite after it lands, without stacked PRs.

The first-wave campaign's `manifest.json` and `roadmap_port_index.json`
record additional target-node detail. An old prepared branch, an unmerged PR,
or a local verification is not evidence that TauCeti accepted the result.

The next retained-code consumption candidates are recorded in
[the existing consumption review](upstream-consumption-review-2026-10-22.md#november-3-retained-code-integration-candidates-not-yet-implemented):
current-pin Mathlib coercive invertibility, then the finite C23/C27 proof
routes after a coherent dependency update. None has been deleted by this
planning update; broader theorem scope is explicitly protected.

## C. Related or independently implemented results: **do not claim as DKPS ports**

These PRs must appear in the census so an eventual narrative can explain
*why* some donor files disappeared and how the mathematical theory developed,
without assigning donor provenance to independent work.

| Upstream PR | Result / relationship | Current provenance judgment |
| --- | --- | --- |
| [#20845](https://github.com/TauCetiProject/TauCeti/pull/20845) | SA-B51 integral change of variables: native `ProjValMeasure.integral_map` and `map_diag`, already in TauCeti pin `463ab293070d4cb355d0a0e036469464070088bc` via integration `7b62c6ac0b3224fcfaba51e714776c6aa505b05d` | Exact roadmap completion by `tauceti-ai-for-science`; the PR explicitly says no external formalization was vendored. Record roadmap delivery without assigning DKPS proof descent or automatically retiring broader local transport. |
| [#25082](https://github.com/TauCetiProject/TauCeti/pull/25082) | **DKPS-derived roadmap item implemented by others:** SSP-C27 finite-dimensional unitarily invariant `sin 2Θ` theorem; current main commit `1f807372ce` | Counts as delivery of our roadmap contribution. Accepted native two-block quadratic-form gap theorem; no direct donor proof adaptation established in this comparison. |
| [#24932](https://github.com/TauCetiProject/TauCeti/pull/24932) | **DKPS-derived roadmap item implemented by others:** SSP-C23 pairwise `π/2` sine-theta theorem, plus its invariant-subspace Sylvester prerequisite; verified on current main at `e87be712e119978b7802ab9f8820d7e727d8264c` | Counts as delivery of our roadmap contribution; implementation by `tauceti-ai-for-science`, citing Bhatia–Davis–McIntosh and Bhatia. Separate proof route from DKPS #19242; direct donor proof adaptation not established. Supersedes that submission, which the user closed on 2026-11-02. |
| [#13247](https://github.com/TauCetiProject/TauCeti/pull/13247) | OG-01–OG-08 Gram rigidity | Independently submitted by `sqrt-of-2`; not a DKPS code port |
| [#13380](https://github.com/TauCetiProject/TauCeti/pull/13380) | PD-A07 eigenvector cross term | Independently submitted by `roed-math`; not a DKPS port |
| [#14102](https://github.com/TauCetiProject/TauCeti/pull/14102) | MAJ-A weak majorization/transfer descent | Independently developed by `tauceti-ai-for-science` |
| [#14197](https://github.com/TauCetiProject/TauCeti/pull/14197) | MAJ-A singular-value majorization/factor domination | Independently developed by `tauceti-ai-for-science` |
| [#14662](https://github.com/TauCetiProject/TauCeti/pull/14662) | MAJ-B unitarily invariant seminorm gauge representation | Independently developed by `tauceti-ai-for-science` |
| [#16127](https://github.com/TauCetiProject/TauCeti/pull/16127) | PD-B21/B41–B43 unitary polar decomposition/near-isometry | PR explicitly mentions the DKPS implementation **but says its proof was independently written**, not copied or adapted. Important negative provenance evidence |
| [#16691](https://github.com/TauCetiProject/TauCeti/pull/16691) | SSP-C21/C22 Frobenius/Ky Fan sine corollaries | Specializes accepted TauCeti sin-theta API; no direct donor-source claim found in PR body. Investigate indirect proof-lineage relationship |
| [#18982](https://github.com/TauCetiProject/TauCeti/pull/18982) | SA-B25 measurable PVM reindexing | Builds on accepted PVM foundation; no direct donor-source claim in PR body; relationship still to audit |
| [#19010](https://github.com/TauCetiProject/TauCeti/pull/19010) | SSP-D13 dilation perturbation isometry | Builds on accepted DKPS-derived #18946; conceptual descendant possible, but direct source reuse unverified |
| [#19145](https://github.com/TauCetiProject/TauCeti/pull/19145) | SA-B42 sharp polarized PVM variation (`M21`: on main) | **New downstream proof** on DKPS-derived PVM/polarization foundations; replaces closed #19009, not an unchanged DKPS proof |

### Accepted overlap and additional roadmap PRs omitted from the initial census

A new scan of TauCeti PR descriptions found the following **29 additional
Bors-marked PRs** (besides the direct #14241 above). These belong in the
historical result map even when they do **not** support a claim of direct DKPS
proof adaptation. `I` means the PR expressly denies using/porting the donor
(or describes an independent derivation); `C` means a dependency, parallel
construction or roadmap match merits further comparison, but direct proof
descent is not established. A Bors title here is not yet a full accepted-diff
audit. The original mathematical work of other contributors remains credited.

| PR | Roadmap result or API | Relationship to DKPS |
| --- | --- | --- |
| [#13839](https://github.com/TauCetiProject/TauCeti/pull/13839) | PD: adjoint/singular-value symmetry | I: PR explicitly does not follow the donor proof |
| [#13967](https://github.com/TauCetiProject/TauCeti/pull/13967) | PD-C09–C18: finite singular system | C: accepted named singular-system implementation; donor descent not established |
| [#13980](https://github.com/TauCetiProject/TauCeti/pull/13980) | OG: canonical reducing and projection API | C: extends existing API; retains DKPS attribution for a prior projection-completeness observation, not a fresh bulk port |
| [#14026](https://github.com/TauCetiProject/TauCeti/pull/14026) | MAJ-A18–A25: forward Schur–Horn | I: PR explicitly states from-scratch proof |
| [#14501](https://github.com/TauCetiProject/TauCeti/pull/14501) | OI: elementary approximation-number calculus | I: developed independently of DKPS port #13866 |
| [#14589](https://github.com/TauCetiProject/TauCeti/pull/14589) | OI: approximation number/rank/compactness | I: explicitly independent of DKPS port #13866 |
| [#14936](https://github.com/TauCetiProject/TauCeti/pull/14936) | SSP: Haagerup–Zsidó kernel | I: independently proved, no use of DKPS port #13868 |
| [#15200](https://github.com/TauCetiProject/TauCeti/pull/15200) | PA: trace and Hoffman–Wielandt inequalities | I: expressly not a DKPS port |
| [#15211](https://github.com/TauCetiProject/TauCeti/pull/15211) | PA-B41: Davis eigenvalue change | I: expressly does not port DKPS proof |
| [#15340](https://github.com/TauCetiProject/TauCeti/pull/15340) | PA: family overlap and principal cosines | I: expressly does not port DKPS implementation |
| [#15360](https://github.com/TauCetiProject/TauCeti/pull/15360) | MSS: positive-semidefinite Gram factorization | I: DKPS formalization explicitly not consulted |
| [#15375](https://github.com/TauCetiProject/TauCeti/pull/15375) | SSP: Haagerup–Zsidó kernel L1 mass | I: direct proof against upstream API, not donor port |
| [#15457](https://github.com/TauCetiProject/TauCeti/pull/15457) | SSP: Lyapunov/separated Sylvester | I: expressly independent of related DKPS proposal #13873 |
| [#15668](https://github.com/TauCetiProject/TauCeti/pull/15668) | PD/SA: Hilbert complexification | C: explicitly cites parallel DKPS construction; proof-copy relationship unestablished |
| [#15899](https://github.com/TauCetiProject/TauCeti/pull/15899) | SA: real Hilbert functional calculus | I: distinct method from acknowledged DKPS real calculus; no code copied |
| [#15917](https://github.com/TauCetiProject/TauCeti/pull/15917) | OI: symmetric gauges on sequences | I: written from sources, not DKPS |
| [#15931](https://github.com/TauCetiProject/TauCeti/pull/15931) | MSS: Hermitian CFC and spectral projectors | I: explicitly not drawn from DKPS implementation |
| [#15962](https://github.com/TauCetiProject/TauCeti/pull/15962) | MSS-C01–C05: sample moments/Chebyshev | I: expressly independent of DKPS proposal #13876 |
| [#15976](https://github.com/TauCetiProject/TauCeti/pull/15976) | SSP: dimension-free Davis–Kahan sine | I: expressly independent of original DKPS port |
| [#15983](https://github.com/TauCetiProject/TauCeti/pull/15983) | PA-B29: equal-rank directed projection-gap identity | C: independent mathematical proof using canonical gap API; prerequisite for DKPS-related #19252 |
| [#16010](https://github.com/TauCetiProject/TauCeti/pull/16010) | OI: Hilbert–Schmidt energy | I: expressly independently formalized |
| [#16061](https://github.com/TauCetiProject/TauCeti/pull/16061) | SSP: interval/exterior Sylvester in UI seminorms | I: expressly independently formalized |
| [#16152](https://github.com/TauCetiProject/TauCeti/pull/16152) | SSP: angular/graph subspaces | I: expressly independently formalized |
| [#16260](https://github.com/TauCetiProject/TauCeti/pull/16260) | PD-A10: RCLike continuous functional calculus | I: independently written realification proofs retain the earlier DKPS real-calculus credit |
| [#16322](https://github.com/TauCetiProject/TauCeti/pull/16322) | MSS: empirical second moments/concentration | I: expressly independently formalized |
| [#16382](https://github.com/TauCetiProject/TauCeti/pull/16382) | SSP/YWS: population-gap eigenblock residuals | I: expressly independently formalized |
| [#16450](https://github.com/TauCetiProject/TauCeti/pull/16450) | PD: canonical polar factor/unitary extensions | I: expressly not copied or adapted from DKPS |
| [#16545](https://github.com/TauCetiProject/TauCeti/pull/16545) | SSP-C17/C18: finite-dimensional interval/exterior sine theorem | C: canonical prerequisite of #19252; proof uses upstream Sylvester machinery, no direct donor-port claim |
| [#16661](https://github.com/TauCetiProject/TauCeti/pull/16661) | SSP/PA: Rayleigh–Ritz, Ritz residual and trial-map angles | I: expressly independently formalized |

These 29 rows and direct #14241 add **30 PRs previously absent from the
65-reference first census**, giving 95 distinct referenced PRs in the
expanded starting ledger. This count describes links *documented*, not
accepted DKPS-derived proofs. It is not an exhaustive search of TauCeti PR
history or a final accepted-commit audit.

Do not convert *"depends on a library whose earlier theorem came from DKPS"*
into *"this entire new proof originated in DKPS"*. A transitive dependency and
an actual proof or mathematical idea lineage are distinct relationships.

## D. October 21 integration-to-retirement frontier: what the three merges unlock

Four PRs were checked against their final subject modules on TauCeti `main`
on 2026-10-21, not merely against Bors titles. Their upstream declarations
are present. **No code is deleted by recording their acceptance.** The
maintained DKPS baseline for the retirement comparisons is commit
`ec7c6d13`, which includes the earlier canonical restriction, seminorm, and
singular-subspace migrations. The C19 consumption below was then compiled in
an isolated checkout against the newly pinned TauCeti main revision.

| Accepted PR and main API | Candidate donor consumers | What can be removed; what must remain |
| --- | --- | --- |
| [#19252](https://github.com/TauCetiProject/TauCeti/pull/19252), `Submodule.mul_projectionGap_le_norm_sub_of_pointIntervalExteriorGap` and `Module.End.mul_norm_sub_starProjection_pointSpectralSubspace_le` in `Projection/SpectralPerturbation.lean` | `ForTauCeti/.../SinTheta/Perturbation.lean`: `opNorm_projection_sub_projection_le` and `opNorm_spectralProjection_sub_spectralProjection_le` | **Upstream consumption:** both local finite-dimensional constant-one duplicates were removed; repository search found no maintained callers. The paper-facing half-line estimate `opNorm_pointSpectralSubspace_sub_le` remains because it has no equal-rank premise and a different spectral-gap shape. Infinite-dimensional, unbounded, and ideal-norm projector results also remain. Depends on independent upstream gap identity [#15983](https://github.com/TauCetiProject/TauCeti/pull/15983) and sine theorem [#16545](https://github.com/TauCetiProject/TauCeti/pull/16545). |
| [#19229](https://github.com/TauCetiProject/TauCeti/pull/19229), `LinearMap.mul_norm_sinThetaMap_rightSingularSubspace_le` and `...leftSingularSubspace_le` in `SingularSubspace/Perturbation.lean` | `YuWangSamworth2015/YuWangSamworth2015/Core/SingularSubspace.lean`: `rightSingularSubspace_sinTheta_le` and `leftSingularSubspace_sinTheta_le`; removed donor-only singular-subspace definitions | **Upstream consumption:** the two paper-facing theorem names were retained and their mathematical estimates already compiled when forwarded to #19229. This follow-on retirement changes their binder types to canonical `Module.End.PointIntervalExteriorGap`, their selected subspaces to `LinearMap.rightSingularSubspace` / `.leftSingularSubspace`, and their sine maps to `Submodule.sinThetaMap`. It deletes two legacy definitions and four private proof conversions. The original donor statement used a common `Icc a b` selection and explicit `0 < δ`; these conditions remain in the new specializations, while upstream itself permits arbitrary separate spectral sets and does not need strict positivity. YWS Hermitian dilation, Gram blocks, and other application results remain, as they are not superseded by these two theorems. |
| [#19268](https://github.com/TauCetiProject/TauCeti/pull/19268), `UnitarilyInvariantSeminorm.mul_map_starProjection_orthogonal_pointSpectralSubspace_comp_le_map_sylvester_apply` (and its automatic-`Ioo` specialization) in `UnitarilyInvariantSeminorm/SinTheta/Spectral.lean` | Former `ForTauCeti/.../SinTheta/Perturbation.lean` wrapper `sinTheta_pointSpectralSubspace_le`; canonical seam in `RoadmapBridge/Integration.lean` | **Upstream consumption completed for the redundant wrapper:** the initial compression/transport proof was later deleted in commit `655c57d8`; the `RoadmapBridge` example applies the accepted rectangular residual theorem directly. The generic invariant-subspace, ordered-gap, spectral-distance and unbounded theorems remain because C19 does not subsume them. Do not resurrect the donor wrapper or count that deleted intermediate proof as a maintained theorem. |
| [#18942](https://github.com/TauCetiProject/TauCeti/pull/18942), `Module.End.IsEigenfamily`, `LinearMap.IsSymmetric.IsOrderedEigenframe`, and `LinearMap.IsSymmetric.CorrespondingEigenblocks` in `Spectral/Eigenframe.lean` | `ForTauCeti/.../Spectral/EigenFrame.lean`, `.../Spectral/ResidualGap.lean`, and YWS symmetric, residual, Procrustes, statistics, and rectangular modules | **Compiled consumption:** the local `TauCeti.IsEigenFamily` structure and `TauCeti.IsOrderedEigenframe` predicate and their duplicate basic lemmas are retired. Maintained consumers use canonical `Module.End.IsEigenfamily` / `LinearMap.IsSymmetric.IsOrderedEigenframe` directly, retaining only the non-upstreamed population-gap `span_eq_spanIndices` and `pointInternalGap_span`. **Follow-on comparison overlay:** `YuWangSamworth2015.CorrespondingEigenblock.toCorrespondingEigenblocks` proves that the YWS fixed-eigenbasis datum supplies TauCeti's arbitrary-frame-based `CorrespondingEigenblocks`, transporting the canonical `spanIndices` to the frame spans explicitly. The reverse implication is false without added separation; the narrower local datum and constructors remain for application-specific index selection. Rectangular Gram-transfer dimension/invariance and the YWS interval-block invariance now reuse accepted `CorrespondingEigenblocks` lemmas, retiring the independent local `reduces_spanIndices` proof. The corresponding-block comparison was subsequently compiled and accepted by the maintainer. **Rectangular follow-on:** direct use of the accepted `IsOrderedEigenframe` for the right/left Gram operators retires both local `IsOrdered*SingularFrame` aliases and their reflexive lemmas, while the canonical `CorrespondingEigenblocks` invariance/finrank lemmas replace private Gram-transfer wrappers. The twelve consumers of the local singular-value norm wrapper now use `TauCeti.opNorm_eq_singularValues_zero` directly. This is a presentation and proof-source change, not a new theorem, altered gap, or acceptance claim. The TauCeti pin already includes #18942. |
| [#19145](https://github.com/TauCetiProject/TauCeti/pull/19145), `ProjValMeasure.polarizedComplexMeasure_variation_univ_le` and `instIsFiniteMeasurePolarizedVariation` in `ProjValMeasure/Variation.lean` | Spectral-measure integration and polarized-measure consumers; inspect `ForTauCeti/Analysis/InnerProductSpace/{ProjValMeasure,BorelCalculus,LinearPMap}` as dependencies become canonical | **No matching maintained local variation theorem was found to delete wholesale.** This is a new sharp bound using DKPS-derived PVM/polarization infrastructure from #17527/#19000, not proof that all donor Borel calculus or unbounded spectral measures can be retired. Enable the canonical `IsFiniteMeasure` instance at qualified consumer sites and eliminate local ad hoc domination arguments only if a true duplicate is located. Replaces closed attempt [#19009](https://github.com/TauCetiProject/TauCeti/pull/19009). |

**C19 wrapper retirement follow-up (2026-10-22):** the donor theorem
`sinTheta_pointSpectralSubspace_le` in `SinTheta/Perturbation.lean` was a
square-operator wrapper around the accepted rectangular theorem. Its only
maintained consumer was the `RoadmapBridge` seam; that example now applies
TauCeti's theorem directly with the selected-space inclusion as the trial map,
and derives the compressed spectrum from
`pointSpectrumIn_restrict_iff` plus
`pointSpectrumIn_pointSpectralSubspace`. The 63-line donor wrapper was deleted.
The generic invariant-subspace, ordered-gap, general spectral-distance, and
unbounded estimates remain in DKPS because #19268 does not subsume them.

**Canonical self-adjoint restriction follow-up (2026-10-22):** the donor
`LinearPMap.reducingRestriction_isSelfAdjoint` theorem and its Davis--Kahan
`PartialMap` forwarding theorem have been removed. Their maintained consumers
now apply the accepted `LinearPMap.IsReducing.isSelfAdjoint_restrict` API
directly, using `reducingRestriction_eq_restrict` only to align the retained
local restriction spelling with the upstream `A.restrict` result. The donor
theorem added only a redundant dense-domain premise (already implied by
self-adjointness) and forwarded to that exact upstream theorem. The local
`reducingRestriction` construction remains for its domain-aware consumers; this
change does not claim that the broader restriction bridge has been retired.
The unbounded Section 8 Theorem 8.2 source module now states its spectral
hypotheses and derives its Ritz blocks directly with `A.restrict hred.isInvariant`
and Tau Ceti's public restriction-domain and coercion lemmas; its hypotheses and
conclusions are unchanged.
The unbounded directed scalar-generic `sin 2Θ` source module now also states its
form-gap hypotheses over canonical `A.restrict` operators and uses Tau Ceti's
restriction-domain, coercion, and self-adjointness results directly; the theorem
scope and conclusions are unchanged.
The upstream result is in the canonical reducing API associated with
[#13980](https://github.com/TauCetiProject/TauCeti/pull/13980); that PR remains
classified as related API refinement, not a direct DKPS proof port.
The now-unused donor and Davis--Kahan symmetry forwarding theorems were also
removed; Tau Ceti's `LinearPMap.IsFormalAdjoint.restrict` is the canonical
symmetry-preservation result, and maintained-source search found no callers of
the forwarding names.
The unused local density and closed-graph restriction wrappers were removed
after confirming that no maintained modules consume them; their statements
follow directly from Tau Ceti's `IsReducing.dense_restrict_domain` and
`IsClosed.restrict`. The Davis--Kahan adjoint-domain forwarding alias is also
gone. Its donor theorem remains because the corresponding upstream adjoint-domain
argument is private, so it is not yet replaceable by a public API.

**Historical dependency pin:** the October 21 YWS consumption overlay updated TauCeti
from `87dad819828705ed8329ff53b9bc53634a064b1a` to
`f91b6396a35d847a87a0d37519325918356bc0fc`, preserving the Lean 4.36.0-rc1
and Mathlib pins. The YWS two-theorem forwarding overlay (v3) compiled at that
pin, as confirmed by the DKPS maintainer. The follow-on canonical-interface
retirement was likewise completed before the present spectral-subspace migration.
Keep the former pin for historical regression triage. This consumption run
verified live TauCeti `main` at `7205a079ee99f6962eb39fadd8067517ae38bf73`
with the same Lean toolchain and Mathlib revision, then committed that pin in
DKPS commit `5cf2439c`.

**Canonical point-spectral-subspace follow-up (2026-10-21):** the maintained
finite-dimensional donor no longer defines `TauCeti.pointSpectralSubspace`.
The old span-of-eigenvectors representation is already provided by the
accepted `Module.End.pointSpectralSubspace` and its
`Module.End.pointSpectralSubspace_eq_span` characterization in
`TauCeti.Analysis.InnerProductSpace.PointSpectrum` (now pinned at
`7205a079ee99f6962eb39fadd8067517ae38bf73`). The migration uses the
upstream subspace directly in the finite-dimensional `ForTauCeti` perturbation
lemmas, paper-facing Davis–Kahan APIs, and the remaining YWS Hermitian-dilation
corollary. It also retires the redundant local span-equation theorem, replaces
the local eigenspace-independence proof by
`Module.End.pointSpectrumIn_pointSpectralSubspace`, and uses
`Module.End.map_pointSpectralSubspace_le` for invariance. This is **not** a
The upstream point-spectral-subspace definition selects precisely the same
eigenvector span, with no extra symmetry or finite-dimensional hypothesis.

**Canonical restricted point-spectrum follow-up (2026-10-21):** the duplicate
`TauCeti.restrictedPointSpectrum` and `TauCeti.PointSpectrumIn` definitions,
their two membership lemmas, and the local proof
`pointSpectrumIn_pointSpectralSubspace` have now been retired against the
accepted [#14418](https://github.com/TauCetiProject/TauCeti/pull/14418)
declarations in `TauCeti.Analysis.InnerProductSpace.PointSpectrum`, introduced
by TauCeti commit `1f2ab68732510bdfccdd517505193dc128901c7d` and present in the
pinned tree `7205a079ee99f6962eb39fadd8067517ae38bf73`. Maintained consumers
now use `Module.End.restrictedPointSpectrum`,
`Module.End.mem_restrictedPointSpectrum_iff`,
`Module.End.mem_restrictedPointSpectrum`, `Module.End.PointSpectrumIn`,
`Module.End.pointSpectrumIn_iff`, and
`Module.End.pointSpectrumIn_pointSpectralSubspace` directly. The upstream
predicate and membership statements express the same eigenvalue/eigenvector
conditions as the donor versions, while the accepted APIs work over general
`RCLike` endomorphisms without imposing the donor's inner-product-space
context. Source-facing Davis--Kahan and YWS statements retain their spectral
sets, gap orientations, scalar generality, and conclusions. Consumers that
previously applied `PointSpectrumIn` as a subset now use the public
`pointSpectrumIn_iff` characterization, since the upstream predicate is
intentionally opaque.

The local `restrictedPointSpectrum_restrict` and
`pointSpectrumIn_restrict_iff` results remain as DKPS-specific bridges between
`A.restrict hU` and ambient eigenvectors; #14418 does not provide that transfer
theorem. The former local `LinearPMap.InvariantSubspace` predicate has since
been deleted in favor of Tau Ceti's canonical
`LinearPMap.IsInvariant`/`LinearPMap.isInvariant_iff`, present in the pinned
revision `dded4e1133eb74742ae658ebd8de8d66f8d2b470`. The old definition and
theorem statement both expressed
`∀ x : A.domain, (x : E) ∈ U → A x ∈ U`; the canonical API has exactly that
statement and scalar/carrier scope. The donor `ReducesSubspace` record has since
also been retired. Its four conjuncts are represented by Tau Ceti's canonical
`LinearPMap.IsReducing`; complementary-projection domain preservation follows
from `sub_starProjection_mem_domain`. Maintained Riccati, spectrum,
unitary-transport, spectral-measure, and paper-facing consumers now use the
canonical record directly, with no forwarding alias. The unused linear-map-valued
`spectralProjection` and its range theorem have been removed in favor of the
accepted `Module.End.pointSpectralSubspace` and its `starProjection`; the separate
linear-map projection helpers remain local because they are used throughout finite
spectral and angle geometry. The core donor and all 25 changed maintained
modules, including the paper-facing finite wrappers, YWS consumers, and
`RoadmapBridge.Integration`, compiled at the pinned dependency revision.
The invariant-predicate retirement and its nine touched Lean modules also
compile at that same pin, including `LinearPMap.Closed`, `UnitaryTransport`,
spectral measure construction, complex spectral descent, unbounded reflection,
both unbounded Riccati interfaces, the reducing-spectrum union theorem, and
natural sine-theta examples. The standalone source UIN conformance module and
the complete `ForTauCeti` and `DavisKahan.All` targets compile at the same pin.
The touched `Challenge.DavisKahan1970.Conformance` and `.Leaderboard`
targets also compile, and comparator preflight passes the migrated point-spectrum
rows. One pre-existing `sinTheta_wholeSpace_symmetricNorming` signature mismatch
remains; the aggregate `Challenge` target also has an unrelated missing
`TauCeti.abs_eigenvalues_sub_le_opNorm` reference in its Mathlib-candidate
leaderboard.

**Canonical Hermitian-dilation follow-up (2026-10-21):**
`YuWangSamworth2015.Core.SingularSubspace` now consumes the accepted
`LinearMap.hermitianDilation` and its symmetry theorem from
`TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic`, replacing the
local product-coordinate dilation, Gram block diagonalization, and their
coordinate, symmetry, and squaring proofs. The source-facing YWS dilation
corollary keeps its spectral-gap hypotheses and angle conclusion, while its
right-hand side is expressed directly as the rectangular perturbation norm via
`LinearMap.norm_toContinuousLinearMap_hermitianDilation_sub` from `.Norm`.
The dilation itself and its square identity are accepted in
[#18946](https://github.com/TauCetiProject/TauCeti/pull/18946) as
`LinearMap.hermitianDilation` and `LinearMap.hermitianDilation_comp_self`;
the exact perturbation-norm equality comes from
[#19010](https://github.com/TauCetiProject/TauCeti/pull/19010), TauCeti commit
`74d007dcb`. The YWS core, Frobenius-Gram, and Theorem 4 consumers compile at
the pinned TauCeti revision.

**Canonical Gram perturbation follow-up (2026-10-21):**
`ForTauCeti.Analysis.InnerProductSpace.Gram.Operator` no longer duplicates the
finite-dimensional right/left Gram difference identities or their operator-norm
bounds. `YuWangSamworth2015.Rectangular.FrobeniusGram` now applies Tau Ceti's
`ContinuousLinearMap.adjoint_comp_self_sub_adjoint_comp_self`,
`self_comp_adjoint_sub_self_comp_adjoint`, and corresponding norm-bound
theorems directly, converting their continuous-map results to algebraic maps
only for the existing Frobenius arguments. The paper-shaped coefficient
wrappers remain downstream and preserve the YWS constants. The stronger
pointwise `norm_gram_sub_gram_apply_le` foundation remains in
`ForTauCeti.Analysis.InnerProductSpace.Singular.Subspace`; its assumptions and
pointwise conclusion still support the symmetric YWS result. Its finite-
dimensional proof now converts those pointwise assumptions to operator norms
and applies Tau Ceti's accepted
`ContinuousLinearMap.norm_adjoint_comp_self_sub_adjoint_comp_self_le` instead
of reproving the Gram estimate by splitting the perturbation into two terms.
The Gram donor, Frobenius, Theorem 4, and rank-one modules compile at TauCeti
`7205a079ee99f6962eb39fadd8067517ae38bf73`.

**Rectangular adjoint-duality follow-up (2026-10-22):**
`YuWangSamworth2015.Rectangular.FrobeniusGram` derives the left Gram
Frobenius bound from the right Gram bound applied to the adjoint, together
with `rectangularFrobenius_adjoint`. This retires a second independent
cross-dimensional Gram expansion and ideal-law proof. The operator-norm
Gram coefficient results continue to consume TauCeti's accepted right and
left Gram perturbation bounds directly. In `Rectangular.RankOne`, a common
private real inequality replaces four repeated coefficient transports.
The fixed-eigenbasis and arbitrary-frame singular-vector interfaces remain
distinct; no theorem, hypothesis, or inequality coefficient changes.
This is local proof consolidation using established upstream Gram bounds,
not a claim that a new Frobenius theorem was accepted upstream.

**Rectangular Frobenius ideal-law retirement (2026-10-22):**
At the existing TauCeti dependency pin `773bcb657352235c6348ff45be9b7f19f147c19e`,
`TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_left`,
`schatten_comp_comp_le`, `schatten_two`, and `schatten_apply_adjoint` directly
subsume the finite-dimensional, cross-dimensional left and two-sided Frobenius
ideal laws and adjoint invariance formerly proved in
`YuWangSamworth2015.Rectangular.FrobeniusGram`. The public local wrappers
`frobenius_comp_rectangular_le_opNorm_mul`,
`rectangularFrobenius_twoSided_comp_le`, and `rectangularFrobenius_adjoint`,
and the private finite-approximation-energy proof have been retired.
The Gram proof and Appendix Lemma A1 now consume the accepted results directly;
the row recovery direction uses the unchanged column contraction theorem on
adjoints. No paper-level theorem/hypothesis, ideal constant, or TauCeti pin is
changed. The independent paper-specific Hilbert--Schmidt ideal framework and
its more general consumers remain.

**Adjoint norm-bound retirement (2026-10-22):**
`ForTauCeti.Analysis.InnerProductSpace.Singular.Subspace` no longer defines a
second pointwise adjoint norm estimate.
`ForTauCeti.Analysis.InnerProductSpace.AlignedBasis` now calls the accepted
`LinearMap.norm_adjoint_apply_le` from
`TauCeti.Analysis.InnerProductSpace.Adjoint`; the other maintained consumer,
rectangular UIN majorization, already called this upstream declaration directly.
The upstream result has the same finite-dimensional hypotheses and pointwise
bound as the deleted donor theorem. This is downstream consumption of an
accepted API, not a new claim about proof provenance: the deleted local proof
was authored by Claude, and no DKPS ancestry is inferred for the Tau Ceti
declaration. The change is verified against the pinned TauCeti tree
`dded4e1133eb74742ae658ebd8de8d66f8d2b470`.

**Invariant restriction-coercion retirement (2026-10-22):**
`ForTauCeti.Analysis.InnerProductSpace.Spectral.Subspace` no longer exports
`coe_restrict_apply_of_isInvariant` as a simp bridge. Its `IsInvariant` predicate
is exposed and reducible, so `LinearMap.coe_restrict_apply` from Mathlib's
`Mathlib.Algebra.Module.Submodule.LinearMap` applies directly to
`A.restrict hU`. The predicate and all restriction hypotheses retain the same
proposition; only the redundant lemma is removed. `DavisKahan.All`, every direct
importer of the donor module, YWS singular-subspace consumers, and
`RoadmapBridge.Integration` compile with the bridge deleted, at Mathlib
`2cabef97b63d3275776b8b060d802de6a6fa1055`.

**Retirement acceptance criterion:** for each replaced local theorem, record
(1) exact upstream declaration and accepted commit; (2) original statement
and hypothesis comparison, including rank, scalar field, spectra/gap
orientation, domains and constants; (3) actual consumer rewrites and deleted
proof LOC; and (4) successful local Lean build. Merely adding a forwarding
bridge or an upstream import **does not** count as donor retirement.

**Latest accepted-main retirement batch (2026-10-22):** DKPS
`0ab9c7cafac4` is migrated to supplied TauCeti main
`f99e274230de08a9a8189a97dbfc910536646449`. The Haagerup--Zsido
exterior Fourier identity, kernel measurability/integrability, and sharp
`pi/2` mass are now consumed directly through upstream
`TauCeti.Analysis.Fourier.HaagerupZsido.{Fourier,Mass}`. This retires
eight maintained DKPS kernel/support modules; only two downstream
source-facing integral proofs change, and both preserve their statements
and normalization. Independently useful generic integral helpers in the
retired support chain are **no longer maintained**, but their retirement
does not prove verbatim upstream ancestry. The local
`ContinuousLinearMap.realAlgebra` / `.realIsScalarTower` definitions also
retire in favor of upstream `TauCeti.Analysis.Normed.Operator.RealAlgebra`,
with consumers preserving opt-in local instances. All nine removed donor
paths had Kitware source headers; this census and Git history preserve
their provenance. The pin and Lake manifest now agree; compilation remains
the maintainer's next gate.

## E. Incomplete Hilbert-space roadmap audit: remaining research

The census is **not exhaustive**. The attached `tauceti-dkps-campaign`
repository (snapshot of 2026-10-21, historical records last refreshed around
2026-10-13/19) covers a first wave and a newer SA/SSP wave, not all external
PRs, all roadmap items, or the final source of every upstream theorem. A
follow-up should cross-reference **every** Hilbert/operator-theory roadmap
milestone against the actual DKPS formalization at its historical proof commits,
including developments submitted by other contributors and results that were
reformulated before integration.

Priority comparison families:

1. `PolarDecomposition`, `OrthogonalGeometry`, `PrincipalAngles`, and
   `Majorization`: independent Gram, polar, angle and gauge implementations;
   determine overlap at the level of theorem statements, proof arguments and
   prerequisite lemmas.
2. `OperatorIdeals` and `SpectralSubspacePerturbation`: singular/approximation
   numbers, symmetric-gauge families, Sylvester/Rosenblum estimates, projection
   gaps, Frobenius/Ky Fan bounds, double-angle/tangent results. Distinguish
   directly ported proof steps from independently rebuilt reductions.
3. `SelfAdjointSpectralTheory`: closed/unbounded partial operators, resolvents,
   spectral sets, PVMs, Borel calculus, spectral grids, domain-sensitive
   restrictions. Track whether an upstream replacement actually removes donor
   implementation and whether hypotheses retain the original scope.
4. `MatrixSpectralStatistics`: rank factorization, eigenframe/threshold
   projectors, concentration, and population-gap results. Distinguish accepted
   narrow support lemmas from a complete theorem chain.
5. Related scopes outside intention #776 (Berge, compact-spectrum
   classification, spectral multiplicity, L2 transport, fourth-order examples):
   record whether the contribution originated here without claiming it landed
   under an unrelated roadmap.

For each accepted PR, capture: PR link and current integration commit; original
DKPS file/declaration and *historical* commit; exact accepted declaration;
comparison of statements (scalar field, dimension, domains, constants, ideal
classes); proof origin (`copied`, `adapted`, `generalized`, `independently
re-proved`, `enabling dependency`, or `unknown`); pre-DKPS ancestry (including
Spectra where applicable); and the downstream donor definitions and bridges
actually retired. The proposed evidence chain is:

`original proof commit -> donor declaration -> campaign extraction -> PR final
diff -> accepted TauCeti declaration -> DKPS consumer migration`.

**Reproducibility anchors:**

- Maintained DKPS proof before upstream-first migration:
  [`acac427e5a34`](https://github.com/AIQ-Kitware/aiq-dkps-formalization/commit/acac427e5a34b769bfe52359216acfc6b6dd5582).
- Canonical-spectrum pause point:
  [`2bca6ddd1558`](https://github.com/AIQ-Kitware/aiq-dkps-formalization/commit/2bca6ddd155878315acdcef2e93049d218d524b3).
- Beginning of the Oct 21 upstream-consumption overlays: DKPS `7cd3d7a11b91`;
  TauCeti dependency `87dad819828705ed8329ff53b9bc53634a064b1a`.
- Earlier campaign donor archive commit: `caf638a3b494b6cf77b26a6b5dc7c9df4653cd49`
  from `tauceti-dkps-campaign/manifest.json` (not the latest DKPS checkout).
- Companion historical records: `tauceti-dkps-campaign/{manifest.json,
  roadmap_port_index.json,port_wave.json,CURRENT_PORT_WAVE.md}`.
- Original Spectra contribution record:
  [`spectra-provenance-map.md`](spectra-provenance-map.md) and
  `retired/Spectra.UPSTREAM.md` in this repository.
- Roadmap intention: [TauCetiRoadmap #776](https://github.com/TauCetiProject/TauCetiRoadmap/issues/776).

This is a **manually curated, non-exhaustive starting point**. Revisit the status and source
classification when a PR changes or a new historical proof comparison is
performed; do not silently convert a hypothesis of influence into an accepted
attribution claim. There is no need for a new polling script or checker.

**Canonical finite-dimensional Sylvester API follow-up (2026-10-22):** the
local `ForTauCeti` `LinearMap`-valued `sylvesterOperator`, its positive-gap
injectivity proof, and the total `solveSylvester` wrapper have been removed.
Pinned Tau Ceti `dded4e1133eb74742ae658ebd8de8d66f8d2b470` provides the
canonical `ContinuousLinearMap.sylvester`, `sylvester_injective`,
`sylvester_sum_eigenvectorBasis`, `sylvester_bijective`, and
`sylvester_apply_eq_iff` APIs. These upstream results use disjoint point spectra
and a continuous-linear-map carrier, so they subsume the local positive-gap
finite-dimensional solver. Repository search found no maintained consumer of
the removed local declarations. The local ordered and interval/exterior gap
predicates remain: they are consumed by source-facing finite-dimensional and
unbounded Sylvester estimates and are not replaced by the upstream equation API.
The parallel bounded `ContinuousLinearMap.sylvesterOperator` and
`sylvesterOperatorL` definitions, their linearity/coercivity wrappers, and the
donor module `ForTauCeti.Analysis.InnerProductSpace.Sylvester.Operator` have
also been removed. Bounded sine-theta, infinite-dimensional Sylvester, and
Rosenblum consumers now state their equations through Tau Ceti's canonical
`ContinuousLinearMap.sylvester`; the two operator-norm sine estimates use its
accepted quadratic-form bound directly. The local operator-norm specialization
`opNorm_le_div_of_comp_sub_comp_eq` was deleted after its consumers moved.
The remaining local Sylvester bounds in `Bound.lean` support unitarily invariant
gauges and other estimates not supplied by the accepted operator-norm theorem.
The `ForTauCeti` and `DavisKahan.All` targets compile after the retirement.

**Accepted modulus and Gram-factor consumption (2026-10-24):** the exact
principal-angle formula for the new smoothed transport problem required loading
the accepted `Projection/AngleOperator.lean` alongside the canonical nonacute
rotation. This exposed duplicate declarations in the local operator-modulus
and Gram-contraction donors. The accepted inputs were inspected at pinned Tau
Ceti `f99e274230de08a9a8189a97dbfc910536646449`; the local pre-migration sources
are preserved at DKPS `fd801aceb`.

| Local mathematics retired or retained | Accepted replacement and actual scope | Provenance disposition |
| --- | --- | --- |
| `ForTauCeti/Analysis/InnerProductSpace/OperatorModulus.lean`: the rectangular modulus construction and its defining, positivity, norm, kernel, and single-operator commutation laws | `TauCeti/Analysis/InnerProductSpace/Modulus.lean`: `ContinuousLinearMap.modulus`, `modulus_comp_modulus`, `eq_modulus_iff`, `isSelfAdjoint_modulus`, `ker_modulus`, and `commute_modulus_of_commute`; real/complex Hilbert spaces of unrestricted dimension | Same mathematical API on the same carrier; local construction and forwarding aliases removed. The old donor headers credit Jon Crall, Claude Fable 5, and OpenAI GPT-5.6 Thinking and identify their DKPS ancestry. This consumption records accepted overlap, not an independently verified claim that the upstream proofs descend from those donors. |
| `ForTauCeti/Analysis/InnerProductSpace/Polar/GramContraction.lean`: equality-based construction, extension, norm, and two-sided factorization laws | `TauCeti/Analysis/InnerProductSpace/Gram/Factor.lean`: the stronger rectangular `factorThru` construction and `exists_contraction_of_gram_eq`, which needs equality of Gram operators and no supplied self-adjoint square root | Local equality construction retired. Its Jon Crall / Claude Opus 5 provenance remains in Git history; no upstream proof-adaptation claim is inferred from the shared theorem name. |
| Two-operator commutation of rectangular moduli | Retained in `ForTauCeti/Analysis/InnerProductSpace/ModulusCommutation.lean`, using the accepted single-operator commutation theorem twice | Genuinely missing consequence; no parallel modulus definition or compatibility aliases. |
| One-sided factorization under Gram domination | Retained and generalized to rectangular `A : E →L[𝕜] G` in `ForTauCeti/Analysis/InnerProductSpace/Gram/Domination.lean`, consuming accepted `factorThru` | The previous square-root-specific consequence is replaced by its natural Gram-inequality form. The accepted construction supplies the factor; the local donor proves the norm-domination implication. Classical mathematics, with no independent novelty claim. |

The maintained historical namespace map is updated to the accepted declaration
names. Source-facing theorem names and the 29-result completion denominator are
unchanged; their proofs consume the accepted foundations directly.
The `ForTauCeti` and `DavisKahan.All` builds passed after this retirement.


### October 25: canonical Hilbert–Schmidt energy and block splitting

At accepted pin `efded067c28ffca3483fd731674eb13b42543fbb`, the installed
`HilbertSchmidt/Basic.lean`, `Isometry.lean`, and `Pythagoras.lean` subsume the
corresponding local energy construction and splitting/invariance proofs.
The pre-retirement donor source is preserved at DKPS `a3a2bd771`.
This is verified accepted overlap; those upstream modules do not establish
proof descent from the local Jon Crall / Claude Opus 5 implementation, so no
new adaptation or PR-origin claim is made here.

| Retired local mathematics | Accepted owner and scope | Consumer disposition |
| --- | --- | --- |
| `ContinuousLinearMap.hilbertSchmidtEnergy`, its defining equation, zero/scalar laws, matrix expansion, adjoint and basis independence | `TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic`; real/complex spaces, arbitrary basis indices, including infinite energy | Consumers use the accepted definition and its public equation. The adjoint identity has the opposite orientation, handled explicitly. |
| `hilbertSchmidtEnergy_comp_left_le`, `hilbertSchmidtEnergy_comp_right_le`, and `enorm_adjoint` | `ContinuousLinearMap.hilbertSchmidtEnergy_comp_le_left`, `.hilbertSchmidtEnergy_comp_le_right`, and Mathlib's isometric-adjoint `enorm_map` | The right-ideal scalar factors are reordered explicitly in the block proof; no old-name aliases remain. |
| `TauCeti.HilbertSchmidt.hilbertSchmidtEnergy_isometry_comp` and `.hilbertSchmidtEnergy_comp_isometry` | `ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp`, `.hilbertSchmidtEnergy_comp_coisometry`, and the two-sided theorem in `HilbertSchmidt.Isometry` | The column-model conjugation and Sylvester flow apply accepted results directly. |
| All three theorems in local `HilbertSchmidt.Pythagoras` | `ContinuousLinearMap.tsum_hilbertSchmidtEnergy_comp_left`, `.tsum_hilbertSchmidtEnergy_comp_right`, `.tsum_tsum_hilbertSchmidtEnergy_comp` | The donor module is deleted. The block decomposition consumes the stronger rectangular theorem directly, without the unnecessary target basis parameter. |
| Local real `hilbertSchmidtNorm` definition and its nonnegativity, zero, scalar, adjoint, triangle, ideal, and operator-domination proofs | Canonical `ContinuousLinearMap.hilbertSchmidtNorm` and its energy-based API in `HilbertSchmidt.Basic` | Source-facing norm statements retain their meaning. The paper square-root-of-approximation-energy identity follows directly from the native basis formula. |

The donor retains the extended-valued ideal gauge and its genuinely remaining
ideal/column-space results, along with three additional energy consequences.
The local extended-gauge presentation is still distinct from the accepted family
gauge. The same-day constructor/completeness retirement is recorded below. The real-norm/extended-gauge identity now
uses the accepted complete-target formula; the source-facing theorems already
work between complete Hilbert spaces.


**Same-day family follow-up:** the exact comparison also identifies
`TauCeti.SymmetricOperatorIdealFamily.hilbertSchmidt` and its underlying
`OperatorIdealFamily.hilbertSchmidt` as the canonical constructors on the same
rectangular/diagonal carriers. The local `TauCeti.hilbertSchmidtIdealFamily`,
its completeness proof, and unused carrier/gauge wrapper lemmas are removed,
with no alias. `SymmetricNormIdeal.hilbertSchmidt` consumes the accepted family
and its completeness instance directly. The source-facing finite-gauge norm
identity is proved using `OperatorIdealFamily.gauge_hilbertSchmidt`; its theorem
name is retained for the paper. The real and complex paper triangle inequalities
also apply the accepted energy-based triangle theorem directly, replacing the
local tensor/complexification detours. The extended-valued gauge and membership
presentation still have downstream consumers and remain the next retirement
cluster. This is accepted-API consumption, not an upstream proof-origin claim.

The family follow-up passed the full default build (21,051 jobs) with warnings
treated as errors, after `lake exe cache get`.
The committed follow-up `e1b3f88d9` also passed explicit `Challenge` and
`DavisKahan.Audits.All` builds (20,831 jobs), after the cache fetch.


### October 25: retire the remaining Hilbert–Schmidt representation

The next consumption pass removes `ContinuousLinearMap.hilbertSchmidtENorm`,
`ContinuousLinearMap.IsHilbertSchmidt`, their closure and gauge laws, and
`TauCeti.chosenHilbertBasisSet` / `.chosenHilbertBasis`. Their pre-retirement
source is preserved at DKPS `51454da84`. No compatibility definitions or aliases
replace them. Extended norm expressions use the accepted rectangular
`OperatorIdealFamily.hilbertSchmidt` gauge directly; finiteness proofs use the
accepted Hilbert–Schmidt energy. The complex column model owns its fixed basis
locally through Mathlib's existing `exists_hilbertBasis`.

The paper-facing full-displacement optimality and vacuity theorems retain their
hypotheses and infinite-energy cases. Their extended-norm expressions now name
the accepted gauge, including both real and complex scalar branches. The source
energy/gauge comparison and finite-norm reading are proved from the accepted
`gauge_hilbertSchmidt` formula. The corresponding supporting declaration names
are `approximationNumberEnergy_eq_hilbertSchmidtGauge_sq` and
`hilbertSchmidtGauge_eq_ofReal_hilbertSchmidtNorm`; no old-name wrappers remain.

Three genuinely remaining consequences stay in the donor: pointwise-on-a-basis
Fatou for the canonical energy (`hilbertSchmidtEnergy_le_liminf`, now without
completeness hypotheses), negation of the real norm, and the real-norm contraction
estimate with native finite-energy hypotheses. The duplicated norm reading,
chosen-basis API and membership predicate are completely removed from maintained
Lean sources. This records accepted overlap, not an independently established
upstream proof-adaptation claim.

The representation retirement passed the full default build (21,051 jobs),
with warnings treated as errors, after the cache fetch.


**Reconciliation follow-up:** the complete donor
`ForTauCeti.Analysis.OperatorIdeal.ApproximationNumber.EnergyComparison` is removed.
The two live consumers, the Schatten-2 endpoint and principal-sine energy identity,
apply accepted `ContinuousLinearMap.tsum_singularValue_sq_eq_hilbertSchmidtEnergy`
directly, converting the already-stated real approximation numbers termwise.
The paper-owned `approximationNumberEnergy_eq_basisEnergy` likewise uses that
accepted unrestricted-dimensional identity; its statement is unchanged.

The removed one-sided bounds are subsumed by accepted
`hilbertSchmidtEnergy_le_tsum_singularValue_sq` (no completeness) and
`tsum_singularValue_sq_le_hilbertSchmidtEnergy` (complete source).
The removed compactness endpoint is available as
`ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top` in accepted
`HilbertSchmidt.Columns`, whose module was explicitly compiled. Obsolete finite-basis
truncation/compression helpers had no remaining consumers outside the deleted
module; their retirement does not claim that each helper was independently ported.
Original Kitware/Jon Crall/Claude Opus 5 authorship remains in Git history at
`57447d82a`. Accepted overlap is verified at the unchanged Tau Ceti pin; proof
descent is not inferred from matching statements.

Ideal consumers now import the accepted family directly. The remaining donor
contraction-norm theorem is imported explicitly by its actual Theorem 6.2 consumer,
rather than exposing the obsolete representation transitively.

The reconciliation retirement passed the full default build (21,049 jobs),
with warnings treated as errors, after `lake exe cache get`.
The committed checkpoint `1f2946e00` also passed explicit `Challenge` and
`DavisKahan.Audits.All` builds (20,829 jobs), after the cache fetch.
The full signature preflight matched all 42 implemented comparator targets;
the three deliberately declared missing solutions remain skipped.


### October 25: consume the canonical Hilbert–Schmidt column operator

At unchanged accepted pin `efded067c28ffca3483fd731674eb13b42543fbb`,
`TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns` supplies
`HilbertBasis.columnOperator : ℓ²(ι, F) →L[𝕜] E →L[𝕜] F`. Its carrier is the
same Mathlib `lp` used by the donor, and its defining inner-product series agrees
with the old basis-coordinate series through `HilbertBasis.repr_apply_apply`.
The pre-retirement donor is preserved at DKPS `ac1aa9379`.

The three donor modules `HilbertSchmidt.Lp`, `.Space`, and `.Conjugation` are
removed, together with `ofLp`, `columns`, their reconstruction, membership,
injectivity, linearity and norm proofs, and the `ofOperator` wrapper in
`Sylvester.Group`. No compatibility definitions or forwarding aliases replace them.
Consumers use `columnOperator_mk`, `columnOperator_injective`, the native energy
and norm identities, and the bundled map's `map_add` / `map_sub` / `map_smul`.
The local pointwise-convergence wrapper is also removed: continuity of the native
bundled operator and continuous evaluation supply the generator proof directly.

Both the Sylvester flow and the block action are now constructed directly as
Mathlib `lp` column families. Their real/complex scope, arbitrary basis index
types, infinite-dimensional setting and unbounded generator-domain conclusions
are retained. The block norm proof uses accepted Hilbert–Schmidt ideal laws;
unitarity of the flow uses accepted isometry/coisometry norm invariance.
The paper-owned fixed-basis model and its theorem names remain in the source
layer, with their represented operators stated as the canonical `columnOperator`.

Remaining analytic estimates for strong continuity, block reassembly, and the
unbounded Sylvester generator have no corresponding declaration in the installed
accepted tree under the inspected APIs and remain donor mathematics. This is
verified accepted overlap, not an independently audited claim that the upstream
column proofs were adapted from these Jon Crall / Claude Opus 5 donors. The older
Spectra tensor presentation was already replaced independently by the Mathlib
`lp` model; its attribution remains in Git history and the existing provenance.

The column-model retirement passed the full default build (21,045 jobs), with
warnings treated as errors, after `lake exe cache get`.
The committed column checkpoint `3d9bea88c` also passed explicit `Challenge`
and `DavisKahan.Audits.All` builds (20,825 jobs), after the cache fetch.


### October 25: detach Gram norm identities from the local Schatten power sum

`nuclearENorm_gramOperator` (complex Hilbert spaces) and its private real source
counterpart retain their arbitrary-dimensional, extended-valued statements without
finiteness hypotheses. They now apply accepted `nuclearENorm_def`,
`OperatorIdealFamily.gauge_hilbertSchmidt`, and
`tsum_singularValue_sq_eq_hilbertSchmidtEnergy` directly, combined with the
remaining donor Gram singular-value identity. No new bridge declaration is added.
The existing real approximation-number view is still used by the unmerged Gram
identity; this does not claim completion of that separate carrier migration.

The unused `schattenENorm_one` and replaced `schattenENorm_two` wrappers are
removed. Accepted `Family.TraceClass` and `Family.HilbertSchmidt` own the normed
endpoints. No maintained production module now imports `Family.Schatten` from
`ForTauCeti`. That donor remains for its stronger exponent scope: homogeneity,
operator-norm and ideal bounds, and lower semicontinuity hold for all `0 < p`,
including `p < 1`, while the accepted normed Schatten family requires `1 ≤ p`.
This retirement records accepted overlap at the unchanged pin, without asserting
historical proof descent. Pre-retirement proofs remain at DKPS `760da90e3`.

The Gram endpoint follow-up passed the focused three-module build (7,544 jobs)
and full default build (21,045 jobs), with warnings treated as errors, after
the respective `lake exe cache get` calls.


### October 25: remove the local operator-norm family

The accepted `SymmetricOperatorIdealFamily.opNorm` has the same arbitrary-Hilbert,
scalar-generic, diagonal-universe scope as local `operatorNormFamily`. Its
`opNorm_toOperatorIdealFamily` equation identifies the underlying family with
accepted `OperatorIdealFamily.opNorm`; the accepted completeness instance then
applies explicitly at the paper constructor and specialization sites. The donor constructor,
completeness specialization, gauge wrapper, and the two paper real-gauge/membership
endpoint wrappers are deleted, with no replacement aliases or bridge definitions.
All consumers now instantiate the accepted symmetric family directly. The paper
core completeness proof uses native `OperatorGauge.Carrier` rather than importing
the retired layer for its transitional `Elem` spelling.

The two unbounded Neumann estimates use Mathlib's `opNorm_comp_le` twice, removing
the otherwise unused local two-sided norm helper. Source theorem conclusions and
ideal scope are unchanged. The legacy historical norm exploration has only its
import redirected; it remains an explicitly unmaintained archive.

Accepted scope was checked in `TauCeti.Analysis.OperatorIdeal.OperatorNorm` at
unchanged pin `efded067c28ffca3483fd731674eb13b42543fbb`; pre-retirement local
source is preserved at DKPS `226aeb096`. This records consumption of accepted
overlap, not a new audit of historical proof descent. Remaining family-carrier
adapters and the genuinely unmerged compact ideal family are separate obligations.

The operator-norm retirement passed the focused build (7,390 jobs) and full
default build (21,043 jobs), with warnings treated as errors, after their
respective cache fetches.


### October 25: retire duplicate compactness and finite-rank approximation proofs

At the unchanged accepted pin, `ApproximationNumber.Compact` provides
`tendsto_singularValue_nhds_zero_iff`,
`isCompactOperator_of_tendsto_singularValue`,
`IsCompactOperator.tendsto_singularValue`, and
`isCompactOperator_iff_tendsto_singularValue`. These cover the donor sequence
criterion, approximable-implies-compact implication, and Hilbert-target converse.
The forward Hilbert-target result still requires no target completeness, and the
accepted arbitrary-domain version permits a seminormed source. The compactness
implication only needs a locally compact field, covering the donor's proper-field
hypothesis. The native sequence formulation uses operator-norm convergence of the
approximants, equivalent to convergence of their norm differences to zero.

The donor `ApproximationNumber.Compact` and `.CompactHilbert` modules are removed.
Their unused quantitative finite-net helper is retired with its proof, without
claiming a separate accepted API for that exact helper. The compact eigenspace
and diagonal consumers apply native convergence results, using the existing real
view only where their unmerged conclusions still mention real approximation
numbers. The remaining compact-adjoint theorem and equivalence use native
singular values exclusively; their real/complex and arbitrary-universe scope
is preserved. No compatibility theorem or alias replaces a retired declaration.

Accepted `Normed.Operator.Compact.FiniteRank` also subsumes both proofs in donor
`Normed.Operator.FiniteRankCompact`. The accepted theorem
`LinearMap.HasFiniteRange.isCompactOperator` permits topological vector-space
targets over locally compact fields, so it covers the donor's normed-space scope.
Both live consumers (the second-primitive snapshots and free-beam affine part)
apply it directly. That donor module is deleted as well.

Pre-retirement source, original Jon Crall / Claude Opus 5 authorship and license
remain at DKPS `a824d8090`; accepted source was checked at Tau Ceti
`efded067c28ffca3483fd731674eb13b42543fbb`. This records accepted mathematical
overlap and direct consumption, without inferring historical proof descent.

The compactness retirement passed the focused five-module build (7,788 jobs)
and full default build (21,037 jobs), with warnings treated as errors, after
the respective cache fetches.


### October 25: consume the accepted isometric-transport adaptation

`TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Isometry` explicitly credits
adaptation of this repository's donor `ApproximationNumber/Isometry.lean` under
the Kitware Apache-2.0 license. Its private sandwich inequality and two-sided
inverse-isometry proof follow the donor construction, now using canonical
nonnegative singular values. The accepted theorem
`singularValue_comp_linearIsometryEquiv T e f n` also generalizes the four normed
spaces to seminormed spaces while preserving arbitrary nontrivially normed
fields, independent universes, and absence of completeness assumptions.
This is an explicit adapted-source relationship, beyond merely sharing a topic.

The local `approximationNumber_comp_linearIsometryEquiv` and its private
contraction helpers are removed with their entire donor module. The remaining
diagonal-realization uniqueness proof uses the native theorem directly, through
the existing real approximation-number equation; no replacement alias is added.
The historical norm exploration has its import redirected and remains unmaintained.
The unmerged uniqueness theorem itself is retained.

Pre-retirement source is DKPS `42f55fbe8`; the accepted file and its explicit
provenance were compared at Tau Ceti `efded067c28ffca3483fd731674eb13b42543fbb`.
The accepted header credits Jon Crall and GPT-6; original local Jon Crall
attribution and the Kitware license remain preserved in history and this ledger.

The isometric-transport retirement passed its focused build (6,744 jobs) and
full default build (21,037 jobs), with warnings treated as errors, after the
respective cache fetches.


The three retirement checkpoints (`a824d8090`, `42f55fbe8`, `b82f80b42`) also
passed explicit `Challenge` and `DavisKahan.Audits.All` builds (20,813 jobs),
after `lake exe cache get`. Their combined maintained Lean diff removes a net
557 lines and five donor modules. Paper and visualization files were untouched;
the three original untracked files remain outside the builds and commits.

The broader consumption goal remains open. One precise next comparison is local
`le_approximationNumber_of_lt_rank` in `ApproximationNumber.MinMax` against
accepted `le_singularValue_of_lt_rank` in Tau Ceti's module of the same name.
Both conclude the coercivity lower bound from `(n : Cardinal) < rank V`; the
local input quantifies over subtype vectors, whereas the accepted input uses
`∀ x ∈ V`. The accepted result permits a seminormed target and only a
nontrivially normed field. Migrate its consumers to the native sequence before
removing the real-valued wrapper, and compare the other min–max declarations
individually rather than treating the whole donor as redundant.

The full comparator signature preflight matched all 42 implemented targets
on raw universe signatures and full types. Three explicitly declared missing
solutions remain skipped; no external comparator run or source-completeness
claim is inferred. The auxiliary local-only name parser still has its recorded
imported-declaration limitations; it is not a substitute for these compiler checks.


### October 25: consume the canonical min–max bounds and concrete formulas

At unchanged Tau Ceti pin `efded067c28ffca3483fd731674eb13b42543fbb`, accepted
`ApproximationNumber.MinMax` supplies the coercive-subspace lower bound, its
independent-family and unit-vector variants, the orthogonal-tail upper bound,
and the exact infimum formula. The zero-based rank convention agrees throughout.
The coercive lower bound only needs a normed source over a nontrivially normed
field and a seminormed target; its unit-vector version assumes `RCLike` without
requiring an inner product. The orthogonal-tail formula requires a complete
inner-product source but allows an incomplete seminormed target. These cover the
respective donor hypotheses without adding compactness or finite-dimensionality.

The three local lower-bound wrappers and their proofs are removed. Homogeneous
consumer arguments now apply `le_singularValue_of_linearIndependent` directly;
the tangent residual estimate uses `le_singularValue_of_lt_rank_of_unit_norm`
on its selected span. The compact eigenvalue consumer uses
`singularValue_le_nnnorm_comp_orthogonal` directly. Public source-facing theorem
statements, including trial-space and tangent spectral mapping, are unchanged.
The unused projection-form infimum and its kernel/rank support are retired as an
accepted mathematical overlap; this does not claim that every auxiliary helper
has a separately named upstream counterpart. The source-dimension cutoff is
provided by accepted `singularValue_eq_zero_of_rank_domain_le`.

The duplicate `ApproximationNumber.Examples` module is removed. Accepted
`singularValue_id` and `Submodule.singularValue_starProjection` give the full
cardinal-rank profiles, including infinite rank and zero spaces, without
completeness. Both source block-shift cutoff consumers use accepted
`singularValue_eq_zero_of_rank_le`, converting their finite-rank bound directly.
No forwarding aliases replace the retired examples. The separate diagonal example remains, with its obsolete module-migration
commentary removed; comparison with accepted `FiniteDiagonal` is a follow-up.

The donor `MinMax` module retains only the rectangular projection/restriction
norm identity, its closed-unit-ball formula, and the spectral-band estimate.
Exact accepted equivalents of these three declarations were not identified;
they are preserved rather than deleted merely because other min–max results
are accepted. Their statements and the spectral-band sign hypothesis remain.
The real approximation-number view is still used by unmerged conclusions; its
complete carrier migration is a separate remaining obligation.

Pre-retirement source and original Kitware/Jon Crall/OpenAI GPT-5.6 Thinking and
Claude Opus 5 attribution remain at DKPS `7109db970`. This comparison records
accepted scope and direct consumption without inferring historical proof descent.

The adjusted trial-space and tangent leaves passed the focused build (7,152 jobs).
The full default build (21,037 jobs) then accepted all migrated consumers, with
warnings treated as errors, after the respective cache fetches.


### October 25: retire the finite Eckart–Young and rank-cutoff donors

Accepted `ApproximationNumber.EckartYoung` supplies
`ContinuousLinearMap.singularValue_eq_linearMap_singularValues`, with the same
scalar-generic finite-dimensional source and target scope and independent
universes as the donor identification. The proof and its unused auxiliary
Eckart–Young bounds and corollaries are removed with donor `FiniteDimensional`.
The accepted module also supplies `LinearMap.abs_singularValues_sub_singularValues_le`;
the local CLM perturbation wrapper had no live theorem consumers and is deleted.
The remaining paper, Ky Fan and sandwich consumers use the accepted equation
directly; no forwarding declaration replaces the retired identification.
The unused lower-bound wrapper in `ApproximationNumber.Core` and its downstream
re-export are also removed. The existing real-valued equality used by source
consumers remains an explicitly unfinished representation obligation.

Accepted `ApproximationNumber.Compact` proves
`singularValue_eq_zero_iff_rank_le` over a complete nontrivially normed field,
without requiring a finite-dimensional source or an inner product. It therefore
strictly subsumes the donor `Rank` proof. That module and its unused finrank
wrapper are deleted, and the roadmap examples now state and prove the native
rank characterization and the finite linear-map singular-value cutoff.

The unused donor `DiagonalExample` is also removed. Accepted `ApproximationNumber.FiniteDiagonal` supplies
`ContinuousLinearMap.singularValue_eq_of_pairwise_inner_eq_zero`, which gives the sorted norms of orthogonal basis images.
For `diagOp b x`, the images are `x i • b i`; orthogonality and `x i ≥ 0` give
norms `x i`, so it covers the square donor's antitone nonnegative case.
`Matrix.singularValue_toLin_of_ite_val_eq` and its vanishing-tail theorem go
further, covering rectangular diagonal maps of unequal dimensions. The accepted
module was explicitly compiled. This does not retire the legacy `diagOp` or
finite singular-value accessor: their consumers are a separate carrier migration.
The unmerged `lp` diagonal realization and the unmerged infinite-dimensional
results are retained.

Pre-retirement DKPS source is `6f7249290`, preserving the Kitware Apache-2.0
license and original Jon Crall, OpenAI GPT-5.6 Thinking and Claude Opus 5
attribution. Accepted statements were compared at unchanged Tau Ceti pin
`efded067c28ffca3483fd731674eb13b42543fbb`. This is verified mathematical overlap,
without asserting a newly established historical proof-descent relationship.

The Eckart–Young/rank retirement passed the focused consumer build (7,644 jobs),
including explicit compilation of accepted `FiniteDiagonal`, and the full default
build (21,031 jobs), with warnings treated as errors, after the respective cache
fetches. The full build also validates removal of the unused core re-export.


The min–max and Eckart–Young checkpoints (`6f7249290`, `cac7793ee`) passed explicit
`Challenge` and `DavisKahan.Audits.All` builds (20,807 jobs), after the cache fetch.
Together they remove a net 1,083 Lean lines and four donor modules, without new
compatibility definitions. The remaining converse min–max predicate and global
capability class are not retired by these checkpoints; accepted
`TauCeti.HasMinMaxLowerBound.of_completeSpace` is the next documented comparison.

The full signature preflight matched all 42 implemented comparator targets
on universe signatures and full types. The three explicitly declared missing
solutions remain skipped. No external comparator or source-completeness claim
is inferred; the auxiliary local-only name parser retains its documented
imported-declaration limitations.

### October 25: consume the native converse min–max theorem

Accepted `TauCeti.HasMinMaxLowerBound.of_completeSpace` in
`TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax` supplies the strict
threshold witness `0 ≤ r < aₙ(T)`: a coercivity constant `s > r` on the span of
`n + 1` independent vectors. It works uniformly over `RCLike`, with a complete
inner-product source and a possibly incomplete seminormed inner-product target;
source and target universes are independent. The accepted proof uses the
quadratic-form/orthogonal-tail dichotomy, rather than field classification.

The duplicate `MinMaxUpper` and `MinMaxReal` modules are deleted. The separate
local predicate, `HasMinMaxLowerBoundEverywhere` class, scalar-transport proof of
that class, and fixed-field threshold wrappers are removed. Consumers use the
native predicate and its public equation, or the accepted complete-source theorem
directly. Accepted `ContinuousLinearMap.kyFanGauge_add_le` replaces the redundant
field-specific triangle wrappers; no compatibility aliases replace them.

The finite-restriction localization, LUB, and epsilon consequences remain genuine
unmerged donor results, now in `TauCeti.HasMinMaxLowerBound`. Their explicit native
predicate hypothesis preserves their conditional incomplete-source scope. The
Ky Fan argument conditional on approximation by particular finite restrictions
also remains. Real and complex strong-cutoff consequences, projection estimates,
scalar-transport invariance, and broader Schatten results are retained. These are
not claimed to be separately accepted merely because they use accepted input.

Consumers no longer request the obsolete capability class. Unused target
completeness hypotheses are dropped from real complexification equalities,
selected cutoff limits, pointwise norm comparison, and Schatten triangle results.
The strict threshold, witness count, and source theorem norm scope are preserved.
The Challenge audit names the native Ky Fan theorem and the retained generic
finite-restriction LUB at their actual owners.

Pre-retirement source at DKPS `c891a88ec` preserves Kitware Apache-2.0 licensing
and the Jon Crall, GPT-5.6 Thinking, and Claude Opus 5 attribution in the respective
modules. Accepted scope was compared at unchanged Tau Ceti pin
`efded067c28ffca3483fd731674eb13b42543fbb`. This records direct consumption and
mathematical overlap, without inferring historical proof descent. Extraction
metadata records both the retired and retained declaration owners.

The focused consumer build passed (7,166 jobs), after the cache fetch. The full
default build passed (21,027 jobs), with warnings treated as errors, and was
immediately committed as `cb95b5cfa`. Explicit `Challenge` and
`DavisKahan.Audits.All` builds then passed (20,801 jobs), after their cache fetch.
The local-only declaration-name parser still reports imported upstream names as
missing, including the native Ky Fan theorem that the explicit Challenge build
successfully resolves; it is not compiler evidence. Papers and visualizations
are outside this maintenance checkpoint.

The full comparator signature preflight passed for all 42 implemented targets
on universe signatures and full types; the three declared absent solutions
remain skipped. This is signature validation, not an external comparator run
or a claim that the full source paper is complete.

### October 25: retire the duplicate Ky Fan ideal construction

Revalidation at DKPS `4caeeee43` found that
`ApproximationNumbers.ScalarGeneric` still constructed the finite Ky Fan family
and reproved its completeness, despite an older extraction-manifest label
describing that body as retired. The actual duplicate is now removed, together
with the four local gauge/carrier accessors. Historical namespace-map entries
record these declarations as removed rather than forwarding to aliases.

Accepted `TauCeti.OperatorIdealFamily.kyFan` in
`TauCeti.Analysis.OperatorIdeal.Family.KyFan.Basic` supplies the four ideal laws
and finite gauge for every positive `k`, over arbitrary `RCLike` fields and
complete inner-product sources and targets. Its `kyFan_isComplete` instance
supplies completeness, with independent source/target universes. Accepted
`Family.KyFan.Dominance` supplies `isKyFanDominant_kyFan` and the adjoint-invariance
theorem `OperatorIdealFamily.gauge_adjoint` on a single universe.

The source-specific `KyFanDominantIdealFamily.kyFan` now stores that accepted
family directly, obtains completeness by instance search, and obtains its
dominance and adjoint fields from accepted theorems. Tau Ceti's constructor is
an operator-ideal family, not a separately accepted symmetric constructor: the
extra symmetric structure is assembled inside the existing source norm package.
No replacement generic adapter, constructor alias, or forwarding export is added.
The private symmetric-family adapter in `InfiniteDimensional.Ideals.Symmetric`
is also removed; the square-ideal specialization consumes the source package.

Source rank-one normalization and the two-term beam example use the accepted
family through that package. Their mathematical statements and source scope
remain intact. The native gauge is an `ENNReal` coercion of the canonical
`NNReal` Ky Fan sum; the remaining real source views are numeric coercions.
The explicitly noncompiling historical exploration snapshot is preserved as
history, not counted as a current consumer or compiler evidence.

Pre-retirement source and the Jon Crall/GPT-5.6 Thinking attribution remain at
`4caeeee43`; Kitware Apache-2.0 licensing is preserved. Accepted statements were
compared at unchanged Tau Ceti pin `efded067c28ffca3483fd731674eb13b42543fbb`.
This records direct consumption and mathematical overlap, without inferring
historical proof descent from matching statements. The extraction manifest now
describes the actual replacement and corrects its prior retirement overstatement.

The focused build passed (8,096 jobs), including source normalization, square
ideals, and the beam consumer, after the cache fetch. The full default build
then passed (21,029 jobs), with warnings
treated as errors, and was immediately committed as `89ee0d4ae`.

### October 25: remove the transitional ideal carrier API

The former donor `Family.Basic` module is deleted. Consumers use accepted
`OperatorIdealFamily.operatorGauge`, `OperatorGauge.finiteSubmodule`, and
`OperatorGauge.Carrier` directly. The local `carrier` and `Elem` type aliases,
`val` accessors, membership and arithmetic forwarding lemmas, and duplicate
composition and Cauchy-sequence arguments are removed without replacement
compatibility declarations. The unused gauge-subtraction namespace-map entry
records removal rather than pointing to the deleted theorem.

Accepted `Family.Carrier` supplies the family completeness class and its native
carrier instance and the two composition-closure theorems. Accepted `Carrier`
supplies the normed carrier, its map to bounded operators, its norm formula and
its arithmetic rules. The paper real-valued Cauchy-completeness consequence now
constructs and takes limits in that native carrier. The source norm view retains
its numeric finiteness and `toReal` presentation, with the membership equivalence
renamed to `mem_iff_mem_finiteSubmodule` and its source-presentation consumer
migrated in the same change.

The compact-ideal realization and modulus-invariance results are unmerged
mathematics and are preserved. Their membership statements now use the native
finite-gauge submodule. `compactOperatorIdealFamilyCarrierEquiv` is the retained
isometry to Mathlib's compact-operator submodule, now stated over the native
carrier; compact-family completeness still follows from that isometry and
operator-norm closedness. This does not assume that operator-norm completeness
implies completeness for arbitrary ideal gauges.

The genuinely unmerged `OperatorIdealFamily.gauge_blockSum_le` remains with its
original hypotheses and declaration name in donor `Family.BlockSum`. Its only
import is accepted `TauCeti.Analysis.OperatorIdeal.Family`, and its proof now
uses the accepted left/right contraction estimates. No exact accepted block-sum
statement was found in the inspected native sources, so the theorem is neither
deleted nor counted as accepted. The module plan and extraction manifest record
this retained owner separately from the retired carrier facade.

Pre-retirement source is DKPS `89ee0d4ae`, preserving the respective Jon Crall,
OpenAI GPT-6, Claude Opus 5, and GPT-5.6 Sol attribution and Kitware Apache-2.0
licensing. Scope comparisons use unchanged Tau Ceti pin
`efded067c28ffca3483fd731674eb13b42543fbb`; mathematical overlap alone is not
proof of historical descent. No paper or visualization files are changed.

The focused donor/consumer build passed (7,794 jobs), after the cache fetch,
including the source-presentation endpoint. The full default build then passed
(21,029 jobs), with warnings treated as errors,
and was immediately committed as `851b07d82`. Both this and the Ky Fan checkpoint
then passed the explicit `Challenge` and `DavisKahan.Audits.All` build (20,801
jobs), after its cache fetch. Together they remove a net 279 Lean lines while
preserving the unmerged block-sum, compact-family and modulus mathematics.
The local-only declaration-name parser retains its documented imported-name
limitations; the explicit compiler audit resolves the native targets it reports
absent. This is build evidence, not a full-paper completion claim.

The full comparator signature preflight also passed for all 42 implemented
targets on universe signatures and full types; the three declared absent
solutions remain skipped. No external comparator run is inferred.

### October 25: retire the redundant complete-family aggregate

The local `KyFanDominantIdealFamily` record, its stored `isComplete` field and
its coercion to `FanDominantIdealFamily` are removed. There is no replacement
type alias or conversion instance. The existing `operatorNorm`, `kyFan`,
`kyFan_mem` and `kyFan_gauge` declarations now live in the remaining
`FanDominantIdealFamily` namespace; consumers and the namespace map follow
those actual owners. This does not claim that the remaining dominance record
or its real-prefix field is canonical or retired.

The comparison with native completeness exposed an unnecessary restriction in
the analytic interfaces. The interval/exterior Sylvester proof now applies its
complete symmetric-ideal kernel to each positive finite Ky Fan gauge, obtains
that carrier's completeness from accepted
`TauCeti.OperatorIdealFamily.kyFan_isComplete`, and transfers the prefix bounds
by Fan dominance. The ordered branches already supply the required prefix
bounds. Consequently `davisKahan1970_sylvester_of_spectrumGap`,
`davisKahan1970_sylvester_complex`, and the real descent accept an arbitrary
`FanDominantIdealFamily`, without an ideal-completeness hypothesis.

The sine and double-angle consumers are migrated at that weaker scope. Pure
residual, frame, projection-product, reflection and modulus transport lemmas
also drop their unused ideal-completeness hypotheses. The modulus consequence
uses the existing rectangular modulus-invariance theorem directly instead of
constructing a complete square-ideal record. The finite-interval problem
specializations use the stronger all-gap Fan-family theorem. The tangent-two
companion reuses its sine bound and a private scaled inverse-cosine estimate;
this remains the reflected-overlap companion, not a new identification with
the functional-calculus tangent.

The genuine completeness requirements remain on the bounded-inverse and
integral analytic kernels. Their complete symmetric-family scope, including
families without a Fan-dominance hypothesis, is preserved. Ambient Hilbert-space
completeness, self-adjointness, domains, bounded residuals, gap alternatives,
positive constants and quarter-acuteness assumptions are retained wherever
required. No compactness or finite-rank assumption replaces the unrestricted
operator scope: only the number of terms in the testing Ky Fan gauge is finite.

Accepted `OperatorIdealFamily.IsComplete` is a property of native gauge carriers;
it is not a separately accepted copy of the retired aggregate. The native Ky Fan
completeness theorem covers complete `RCLike` inner-product sources and targets
with independent universes. The source bundle's existing diagonal-universe
scope is retained. Pre-retirement DKPS source is `8d72b6c98`, preserving its
respective authorship and Kitware Apache-2.0 licensing. The accepted comparison
uses unchanged Tau Ceti pin `efded067c28ffca3483fd731674eb13b42543fbb`; direct
consumption does not establish historical proof descent or historical novelty.

The current norm-class readings, Theorem 6.3 clause mapping and Section 2 variant
metadata are updated by hand. The weaker normalized where-defined norm record
is preserved: unconditional Fan dominance is not inferred from its partial
comparison law. Historical review notes remain historical; the 29-result
denominator and ledger-selected source aliases are unchanged.

Focused builds passed for the Sylvester/normalization core (7,076 jobs) and the
generalized sine/double-angle consumers (7,082 jobs), after their cache fetches.
The full default build then passed (21,029 jobs), with warnings treated as errors,
and was immediately committed as `6aee36cb3`. Explicit `Challenge` and
`DavisKahan.Audits.All` builds passed (20,801 jobs), after the cache fetch.
Papers and visualizations are untouched.

The full signature preflight matched all 42 implemented comparator targets on
universe signatures and full types; the three declared absent solutions remain
skipped. Two stale namespace-map destinations for the previously retired real
Ky Fan triangle wrappers are marked removed. The auxiliary local-only name
parser still has its imported-declaration limitations and other historical map
findings; no broad static-gate pass or external comparator run is claimed.

### October 25: native Fan dominance and spectral gauge equality

The duplicate unconditional real-prefix property
`NormalizedSymmetricOperatorIdealFamily.HasFanDominance` is deleted.
`withFanDominance` takes accepted `OperatorIdealFamily.IsKyFanDominant`
directly. The remaining `FanDominantIdealFamily` record stores that native
property instead of a second comparison law; its operator-norm and finite
Ky Fan constructors use the accepted instances. The record, real-valued views
and constructors still require a subsequent carrier migration; they are not
claimed retired here.

The source-facing `SameApproximationSingularValues.mem_and_gauge_eq` consumes
accepted `OperatorIdealFamily.gauge_eq_of_sameSingularValues`, replacing its
two local majorization proofs. Membership follows from equality of the native
extended gauges. The existing approximation-number relation is converted in
that proof; no public conversion API is added. Rank-one normalization and the
weaker where-defined comparison law remain unchanged, and no ideal-completeness
hypothesis is added.

This records direct consumption at unchanged accepted Tau Ceti revision
`efded067c28ffca3483fd731674eb13b42543fbb`, not a claim of proof ancestry or
historical novelty. Pre-change local source is DKPS `21ecd9818`; its authorship
and licenses remain in place. The focused normalization/singular-value
transport build passed (6,776 jobs), following the cache fetch. Papers,
visualizations and the three original untracked files are untouched.

The full default build passed (21,029 jobs), with warnings treated as errors,
and was immediately committed as `be6357a2e`. Explicit `Challenge` and
`DavisKahan.Audits.All` compilation passed (20,801 jobs), following the cache
fetch. The signature preflight matched all 42 implemented comparator targets
on universe signatures and full types; three declared absent solutions were
skipped. The auxiliary local-only declaration-name parser still reports its
23 existing findings, including accepted imported declarations it does not
index; no broad static-gate or external comparator pass is claimed.

### October 25: retire the Fan-dominant carrier and factories

The remaining `FanDominantIdealFamily` record is deleted. Its `Mem` and real
`gauge` aliases, conversion views, operator-norm/Ky Fan factories and the unused
modulus forwarding theorem are removed with it. Generic consumers now take
accepted `SymmetricOperatorIdealFamily` and the native
`OperatorIdealFamily.IsKyFanDominant` property directly; estimates use the
existing `gaugeReal` view. No replacement record, type alias, exported
constructor adapter or old-name forwarding theorem is introduced.

The source-specific `NormalizedUnitaryInvariantNorm` stores that native family
and property directly, with its rank-one normalization unchanged. The separate
where-defined normalized norm record retains its weaker comparison law. Native
`OperatorIdealFamily.kyFan`, its dominance/completeness instances and its
adjoint-invariance theorem supply the finite testing families inside the actual
source proofs. The ordinary operator-norm specialization uses accepted
`SymmetricOperatorIdealFamily.opNorm`.

The two-part real-valued membership/comparison consequence is consolidated in
the existing source theorem
`mem_and_gauge_le_of_all_kyFanApproximationGauge_le`, now allowing independent
operator pairs. Source-facing Sylvester, sine and double-angle statements keep
their full Hilbert-space, domain, spectral-gap and residual hypotheses. Ideal
completeness remains only where the analytic kernel requires it; complete
symmetric-family kernels without Fan dominance remain intact.

Pre-change local source is DKPS `a54c126cd`, with existing authorship and
licenses preserved. The accepted Tau Ceti pin is unchanged at
`efded067c28ffca3483fd731674eb13b42543fbb`. This is direct API consumption;
matching statements alone do not establish historical proof descent. The
extraction manifest, namespace map and current source norm-class readings
follow the actual declarations. Papers, visualizations, historical exploration
snapshots and the three original untracked files are untouched.

The focused native carrier/normalization build passed (6,764 jobs), following
the cache fetch. The full default build passed (21,029 jobs), with warnings
treated as errors, and was immediately committed as `1be42ccc1`. Explicit
`Challenge` and `DavisKahan.Audits.All` builds passed (20,801 jobs), following
their cache fetch. All 42 implemented comparator targets matched on universe
signatures and full types; three declared absent solutions were skipped.
The auxiliary local-only name parser reports 23 findings, including imported
native declarations it does not index and historical map destinations. No
broad static-gate or external comparator pass is claimed.

A subsequent `git ls-remote --symref` query observed accepted Tau Ceti `main`
at `97bf123075b7f142c1e37b827b6b37c156803248`. This checkpoint retains the
validated `efded067` pin. The next dependency task is to inspect that accepted
revision, align its exact Mathlib/toolchain inputs, repin and retire any further
overlap it supplies. The local approximation-number equality relation and
real-valued facade remain separate migration obligations; this checkpoint does
not claim the whole consumption campaign complete.

### October 25: accepted dependency refresh to `97bf1230`

The accepted Tau Ceti pin is refreshed from `efded067` to
`97bf123075b7f142c1e37b827b6b37c156803248`. Direct inspection of the accepted
manifest and toolchain confirms the same exact Mathlib
`2cabef97b63d3275776b8b060d802de6a6fa1055` and Lean `v4.36.0-rc1` already used
here. `lake update TauCeti` changes only that dependency's manifest entry.

Accepted commit `8e692e2c` (#20399) adds diagonal Riesz measures for star
representations, normal-operator specialization and the general quadratic
star-representation identity. The declaration/type comparison reveals overlap
with the local Borel-calculus diagonal-measure construction. Its retirement is
the next mathematical consumption task, separate from this pin change. No
historical proof-adaptation claim is inferred merely from matching statements;
the local Kitware/Jon Crall/Claude Opus 5 provenance is retained pending that
migration.

### October 25: consume Mathlib's real continuous-function map

The local `TauCeti.BorelCalculus.ofRealLM`, `ofRealLM_apply` and
`star_ofRealLM` declarations are deleted. Their continuous-functional-calculus,
gap-form, restriction and conjugation consumers use accepted Mathlib
`ContinuousMap.realToRCLikeStarAlgHom`, its pointwise formulas and
`isSelfAdjoint_realToRCLike` directly. No alias or old-name forwarding interface
is retained. The restriction-specific composition lemma is renamed
`realToRCLike_comp_specInclCM` to describe its actual carrier.

The diagonal-positivity proof now applies accepted `map_nonneg` and
`ContinuousLinearMap.nonneg_iff_isPositive`, replacing its separate square-root
factorization argument. Its normality, completeness and pointwise nonnegativity
hypotheses are retained. The local diagonal measure and real-functional
construction still exist at this preparatory checkpoint; consuming the newly
accepted `StarAlgHom.representationDiagMeasure` remains a separate migration.

The focused diagonal-measure module compiled (6,295 jobs), following the cache
fetch. Pre-change source is DKPS `32799562e`, with original Kitware/Jon Crall/
Claude Opus 5 provenance retained. The older Mathlib real-function API is
consumed as accepted independent infrastructure; historical proof descent is
not inferred. The extraction manifest records precisely the three retired
declarations and preserves the remaining donor obligations.

The new positivity proof's ordered-operator dependencies are private imports;
the accepted real-function API is public because it occurs in the mathematical
interface. Native symbol evaluation is normalized explicitly to complex casts
in the gap-form identities. The focused central-band and accepted diagonal
measure build passed (7,478 jobs), following the cache fetch, including native
`StarAlgHom`, representation measures and normal-operator diagonal measures.

The full default build passed (21,029 jobs), with warnings treated as errors,
and was immediately committed as `5f82f288d`. Explicit `Challenge` and
`DavisKahan.Audits.All` compilation passed (20,801 jobs), following the cache
fetch. All 42 implemented comparator targets matched on universe signatures
and full types; three declared absent solutions were skipped. The auxiliary
local-only declaration-name parser reports 23 findings, including native
imports it does not index and historical map destinations; no broad static-gate
or external comparator pass is claimed. The source normality/complex-symbol
scope, papers, visualizations and original untracked files are preserved.

### October 25: retire the diagonal Riesz construction

The entire donor module
`ForTauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure` is deleted.
It no longer defines a positive real functional, diagonal measure, finiteness
or regularity instances, integral identities, mass formula or real-symbol CFC
helper API. Borel-calculus, cyclic, multiplicity, real-spectrum and unbounded
spectral-measure consumers now use accepted
`StarAlgHom.representationDiagMeasure (cfcHom ha)` directly. There is no local
measure alias, constructor wrapper or old-name forwarding layer.

Native finite/regular instances, the continuous scalar integral identity,
measure characterization and mass theorem supply the replaced foundation.
Real scalar integral identities are extracted inside the relevant proofs by
taking `Complex.re`. The three real conjugation-invariance arguments compare
continuous scalar integrals instead of exposing a local functional record.
The restriction theorem uses native uniqueness on complex continuous symbols;
its now-unneeded real-symbol composition helper is deleted. The duplicate
finite-sum measure theorem is also removed in favor of Mathlib's instance.

The normal-operator hypotheses, complex symbols, arbitrary Hilbert-space
dimension and real/unbounded consumer scopes are preserved. The remaining
Borel transport, cyclic/multiplicity and unbounded spectral constructions are
unmerged donor mathematics, not claimed accepted by this retirement. The
polarization module and the restriction/naturality core compiled in focused
builds (6,312 and 6,400 jobs), each following its cache fetch.

Accepted Tau Ceti revision is `97bf123075b7f142c1e37b827b6b37c156803248`,
including `8e692e2c` (#20399). Pre-retirement local source is DKPS `9380d70b0`;
original Kitware Apache-2.0/Jon Crall/Claude Opus 5 provenance and the route's
independence from Spectra are preserved in the extraction manifest and Git
history. Matching statements alone do not establish historical proof descent.
The deleted file is removed from live donor clusters and the current file
checklist, preserving every other review mark. Historical semantic-review
snapshots remain historical. Papers and visualizations are untouched.

Validation checkpoint `4f7c6b048` compiled the full default build (21,037
jobs), with warnings treated as errors, after `lake exe cache get`. It was
committed immediately on that success. The separate `Challenge` and
`DavisKahan.Audits.All` build also passed (20,809 jobs), after its cache fetch.
Import-sensitive real Section 8 form bounds now use explicit simplification;
their hypotheses and conclusions are unchanged.

The signature preflight (`check_comparator_signatures.py --no-build`) passed
all 42 compared declarations, with three declared absent and skipped; no
external comparator result is inferred. The tracked mathematical tree is
committed. The original three untracked files remain untouched.

### October 26: consume native equality of singular-value sequences

The relation `ContinuousLinearMap.HasSameApproximationNumbers`, its unfolding
lemma and equivalence proofs are removed. Both source relation aliases
`SameApproximationSingularSequence` and `SameApproximationSingularValues`, and
their duplicated equivalence and prefix-gauge proofs, are also removed.
Maintained consumers take accepted `ContinuousLinearMap.SameSingularValues`
directly; no old relation name or forwarding equivalence is exported.

Accepted `ApproximationNumber.Equivalence` explicitly documents adaptation
from the DKPS donor. Its native nonnegative sequence supports independent
universes and seminormed spaces over arbitrary nontrivially normed fields.
This records explicit proof adaptation at Tau Ceti `97bf1230`, with historical
Kitware/Jon Crall/OpenAI GPT-5.6 Thinking/Claude Opus 5 donor provenance retained.

Additional norm equality and complete-source min--max/pointwise comparisons
remain local on the native carrier. The comparisons permit incomplete targets,
where the accepted factorization route requires complete targets. A semantic
source search also identified accepted `ApproximationNumber.Modulus` results;
the still-local complete-space modulus declarations are the next retirement
obligation, rather than unmerged mathematics. The source norm, Hilbert--Schmidt and subspace transport results retain
their mathematical scope. The existing real-gauge module projects native
equality to scalar approximation-number and gauge equality by coercion; no
old relation or conversion between relation types is maintained. The remaining real approximation-number
and gauge views are a separate migration obligation; this change does not claim
those views retired. Papers, visualizations and original untracked files are
untouched. The native relation/gauge core and focused full-angle, generic
double-angle and selected-branch consumer builds passed (6,712 and 7,646 jobs),
each following its cache fetch. Full default validation will be recorded at
the committed checkpoint.

The native relation checkpoint is `db3ac636f`, committed immediately after the
full default build passed (21,037 jobs; warnings treated as errors).

### October 26: consume accepted modulus invariance

`ContinuousLinearMap.modulus_hasSameApproximationNumbers`, the downstream
`ExactSinTheta` wrapper and its entire `OperatorModulus` forwarding module,
and `Angle.modulus_hasSameApproximationNumbers_rclike` are deleted. Maintained
consumers import accepted `ApproximationNumber.Modulus` and apply
`ContinuousLinearMap.sameSingularValues_modulus` directly over the original
complex or generic `RCLike` field, with arbitrary Hilbert-space dimension and
independent source/target universes. No old-name alias or forwarding theorem
replaces any of these declarations.

The complete-target equisingularity and direct-rotation consumers also use
`sameSingularValues_of_forall_norm_apply_eq` directly. Its stronger source
scope permits removing an unused source-completeness assumption in the
former. The local complete-source comparisons with incomplete targets remain
unchanged; upstream factorization needs complete targets, so they are not
claimed duplicated. The native factorization proof and the former local
min--max proof are distinct routes; historical proof descent is not inferred.

The current file checklist and provenance mappings retire the deleted wrapper.
The historical source-module names remain in provenance. Current-tree and Git-history review confirmed that the separate
`InnerProductSpace.OperatorModulus` donor was already deleted in `f8603c6e6`
when its basic foundations moved to accepted `InnerProductSpace.Modulus`.
Its stale live staging/checklist entries are now retired; historical source
names remain as provenance. Papers and visualizations are untouched.

Validation for `5942b93a5`: the full default build passed (21,037 jobs), and
`Challenge` plus `DavisKahan.Audits.All` passed (20,811 jobs), each following
`lake exe cache get`. All 42 implemented comparator targets matched on universe
signatures and full types; the three declared absent solutions were skipped.
No external comparator result is inferred. After deleting 32 obsolete local
build outputs for the two retired `OperatorModulus` paths, the full default
build passed again (21,037 jobs). Compiler/linter warnings are treated as errors.

The local-only declaration-name parser still reports its 23 imported-native /
historical-map findings; no aliases were added to silence that parser. The
untracked `ProbeModulus.lean` and the workshop export under
`papers/dk_formalization_workshop/ForTauCeti/` still contain legacy imports;
they are outside the maintained Lake build and are preserved under the user's
untracked-file and paper boundary. The three original untracked files remain
unchanged.

Next concrete migration: remove the remaining coordinate-change forwarding
lemmas `SameApproximationSingularValues.comp_isometricEquiv` and
`of_isometricEquiv_comp` from source `Norms/SingularValueTransport.lean` by
using accepted `sameSingularValues_comp_linearIsometryEquiv` in their callers.
The real approximation-number / Ky Fan views also remain a representation
migration obligation. Preserve the genuinely broader incomplete-target
comparison theorems in `ApproximationNumber/SameSequence.lean`; the complete-
target Douglas route is not a scope-preserving replacement for them.

### October 26: retire the coordinate-change forwarding API

The two remaining source coordinate-change wrappers,
`SameApproximationSingularValues.comp_isometricEquiv` and
`of_isometricEquiv_comp`, are deleted. Their callers import accepted
`ApproximationNumber.Isometry` directly and use
`ContinuousLinearMap.sameSingularValues_comp_linearIsometryEquiv`, applying
coordinate identities at the use site. No replacement wrapper or namespace
alias is introduced. Source norm membership and representative packaging stay
in their established paper-facing module.

The real complexification, unbounded residual, scalar-transport, full-angle and
Lemma 6.1 block-coordinate statements retain their mathematical conclusions.
Redundant ambient-completeness assumptions are omitted where the native theorem
permits the stronger statement. Lemma 6.1 makes the isometry coercion explicit
before using its existing coordinate calculation. The historical name map and
isometry extraction record track the exact native replacements and retirements;
the native module explicitly credits the earlier DKPS donor. This is native
consumption, not a new submission or a new historical novelty claim. Papers,
visualizations and the original three untracked files are untouched.

Checkpoint `9b783a9fd` passed the full default build (21,037 jobs, warnings
as errors) and was committed immediately on success.

### October 26: remove the subspace-transport source facade

The `Norms/SubspaceSingularTransport` forwarding module and all three of its
source-name wrappers are deleted. Maintained callers import the genuine
`ForTauCeti` subspace-transport mathematics directly. Its four declarations
now use the canonical `sameSingularValues_*` names; no old-name alias remains.
The donor's unnecessary `SameSequence` dependency is replaced by the smaller
`CanonicalGauge` dependency. Source representative/norm packaging is imported
explicitly where needed. The focused donor, Lemma 6.1, real symmetric and Gram
bridge build passed (7,508 jobs), after its cache fetch.

These generic block transports are unmerged mathematics, not an additional
upstream acceptance claim. The zero-extension theorem retains incomplete
targets, and the other hypotheses and conclusions are preserved. The manifest
now records this donor explicitly, with the prospective target path separated
from acceptance, its current names and its original source provenance. The
retired source module leaves the live checklist; historical source names
remain in provenance. Papers, visualizations and original untracked files
are unchanged.

Checkpoint `8f30839ba` passed the full default build (21,035 jobs, warnings
as errors) and was committed immediately on success.

### October 26: consume projected-subspace completeness directly

The duplicate local proof of
`Submodule.isComplete_coe_of_hasOrthogonalProjection` is deleted from
`InnerProductSpace/ReducingSubspace`. Its consumers now use accepted
`TauCeti.Analysis.InnerProductSpace.Projection.Completeness` under the unchanged
name and hypotheses: every `RCLike` field, complete ambient inner-product
space, and subspace admitting an orthogonal projection. No finite dimension,
nonzero-space condition, or compatibility theorem is added. The focused donor
and subspace-transport build passed (5,008 jobs), after its cache fetch.

The existing opt-in completeness instance remains as local instance packaging;
upstream intentionally offers explicit theorems rather than a global instance.
The local reducing predicate, qualitative API and quantitative orthogonal-block
estimate are preserved. Whole-module retirement is not claimed. Native
`Submodule.IsReducing` is the owner for the next reducing-predicate migration.
The native completeness module acknowledges the DKPS observation; matching
statements alone are not proof-adaptation evidence. Papers and visualizations
are unchanged.

Checkpoint `4ee1a8c10` passed the full default build (21,037 jobs, warnings
as errors) and was committed immediately on success.

### October 26: register the native completeness theorem without an adapter

The local `instCompleteSpaceCoeOfHasOrthogonalProjection` declaration is now
deleted as well. The existing `TauCeti.CompleteSubspace` scope registers
accepted `Submodule.completeSpace_coe_of_hasOrthogonalProjection` itself with
`attribute [scoped instance]`. Existing opt-in consumers retain their scope;
there is no local forwarding instance, alias, or duplicate completeness proof,
and the theorem is not made a global instance. The focused reducing-subspace
and block-transport build passed (5,008 jobs), after its cache fetch.

The local reducing predicate/qualitative API and quantitative orthogonal-block
estimate remain. In particular, native `Submodule.IsReducing` must replace
`ContinuousLinearMap.Reduces` in a separate consumer migration; this cleanup
does not treat the existing local carrier as a final architecture. Papers,
visualizations and original untracked files remain untouched.

Validation for checkpoint `8de5c2569`: full default build passed (21,037 jobs),
with compiler/linter warnings treated as errors. `Challenge` and
`DavisKahan.Audits.All` passed separately (20,811 jobs). Each build followed
`lake exe cache get`. Exact signature preflight passed all 42 compared
declarations on universes and full types; three declared absent solutions
were skipped. No external comparator result is inferred. The native scoped
registration therefore preserves the existing comparator surfaces.

The auxiliary local-only declaration-name parser reports its 23 native-import /
historical-map findings; no aliases were added to silence that parser. Only the
three original untracked files remain outside Git, unchanged. No paper or
visualization changes are included.

The next substantive carrier migration is the bounded reducing predicate:
replace `ContinuousLinearMap.Reduces A U` with accepted
`U.IsReducing (A : Module.End 𝕜 E)` from `InvariantSubspace`, then consume its
invariance and projection-commutation API directly and delete the displaced
qualitative proofs. Preserve the separate quantitative
`LinearMap.norm_starProjection_apply_le_of_mem_orthogonal` statement unless an
accepted theorem covers its actual linear-map / incomplete-ambient scope.
The real approximation-number and Ky Fan views also remain open migration
obligations; no whole-goal completion is claimed by these checkpoints.

### October 26: consume the native bounded reducing carrier

All maintained bounded reducing-subspace statements now use accepted
`Submodule.IsReducing U (A : Module.End 𝕜 E)` from
`TauCeti.Analysis.InnerProductSpace.InvariantSubspace`. The local
`ContinuousLinearMap.Reduces` definition and its symmetric-invariance,
projection-commutation and complement proofs are deleted. Consumers use native
invariant-submodule membership, the projection-commutation equivalence and
`Submodule.isReducing_orthogonal_iff` directly. There is no compatibility
predicate, alias or forwarding theorem. This is an API migration preserving the
real/complex, dimension and completeness scopes of the existing mathematics.

The genuine isometry-conjugation result moves to
`Submodule.IsReducing.map_isometryEquiv`; its proof remains downstream and is
not claimed accepted upstream. The `ReducingSubspace` donor now contains only
the quantitative `LinearMap.norm_starProjection_apply_le_of_mem_orthogonal`
result. The quantitative statement retains arbitrary symmetric linear maps and
incomplete
ambient spaces. A bounded Hilbert-space specialization would not replace that
scope. The source provenance is preserved; native qualitative consumption is
not evidence of historical proof adaptation. Papers, visualizations and the
three original untracked files are unchanged.

Consumers of the accepted projected-subspace completeness result also import
its owning module directly. The residual quantitative donor does not re-export
the native reducing module; qualitative-only importers no longer import the
donor.

The opt-in `TauCeti.CompleteSubspace` registration scope is retired as well.
Consumers register accepted
`Submodule.completeSpace_coe_of_hasOrthogonalProjection` locally with an
instance attribute. No local theorem or instance wrapper replaces it. The
native theorem remains opt-in rather than global, while callers no longer
import the quantitative donor for completeness packaging. Only the two vector
estimate consumers import that donor directly.

Validation for checkpoint `9ed78ed4e`: the full default build passed (21,037
jobs), with compiler and linter warnings treated as errors, and was committed
immediately on success. `Challenge` and `DavisKahan.Audits.All` passed separately
(20,811 jobs); each build followed `lake exe cache get`. Exact signature
preflight passed all 42 compared declarations on universes and full types;
three declared absent solutions were skipped. No external comparator pass is
claimed. The auxiliary local-only name parser retains its 23 native-import /
historical-map findings, with no new findings from this migration.

The bounded reducing carrier migration is now closed. Separate remaining
cleanup includes the real approximation-number and Ky Fan views and the
caller-local projected-subspace completeness instance declarations still
present in some modules. Those can consume the accepted theorem with local
instance attributes too; preserve their actual ambient and scalar hypotheses.
No whole-repository upstream-consumption completion is claimed. The tracked
mathematics is committed; only the three original untracked files remain.

### October 26: consume native directed and sharp projector sine bounds

Delete both `BoundedOperator/SinTheta.lean` and `BoundedOperator/Projector.lean`
from the donor. Their mathematical consumers now invoke accepted
`Submodule.norm_starProjection_comp_starProjection_le_norm_sub_div` and
`Submodule.projectionGap_le_norm_sub_div` from `Projection.SinTheta` directly.
No namespace alias, compatibility module or forwarding theorem remains. The
finite spectral and restricted-spectrum source-facing theorems retain their
statements; only their generic analytic core is supplied upstream.

The native directed theorem is stronger: it requires no ambient completeness,
no symmetry of the source operator, and only invariant subspaces rather than
reducing hypotheses. The native sharp projector theorem permits two different
cuts; the existing common-cut uses specialize them to the same value. A
canonical-consumer example exercises the weaker native hypotheses directly.
The continuity-free `LinearMap` reduced-extension identity remains genuine
donor mathematics, and the other local gap extensions remain where consumed.
The source census's derived projector review target now records the native
bound and its explicit common-cut/projection-norm specialization.

This is consumption of APIs already present at the prior TauCeti pin, not a
claim that the latest main introduced these results. Preserve the native
Spectra-lineage acknowledgement; matching statements do not prove that the
native proof was copied from the DKPS donor. Papers and visualizations are
unchanged.

### October 26: remove redundant subspace-completeness declarations

Replace 23 local forwarding instances in 19 mathematical modules by scoped
registrations of the accepted
`Submodule.completeSpace_coe_of_hasOrthogonalProjection` theorem. Update the
additional tangent consumer that explicitly registered a retired local name.
These are direct native registrations, with no replacement local declaration,
namespace alias or compatibility module. Four stale docstring exemptions are
removed. The native hypotheses are the same: a complete ambient inner-product
space and an orthogonally complemented subspace, over any `RCLike` field.
The registration stays local because global registration would cycle with
Mathlib's converse projection instance. Finite-dimensional ambient-completeness
proofs and proofs with other hypotheses are unchanged.

This continues direct consumption of the accepted completeness API; it does not
introduce new mathematics or assert additional upstream proof ancestry.
The preceding bound migration compiled in the full default build (21,035 jobs)
and was committed immediately as `64e6b3804`.

### October 26: source ownership of the scalar-norm transport module

Move `OperatorIdeal/SymmetricNormingScalarTransport.lean` to
`Sources/DavisKahan1970/SineTheta/Norms/ScalarTransport.lean`, beside the
source-defined `SymmetricNormingFunction` that its theorems concern. Keep every
declaration name, hypothesis and proof unchanged. Update both mathematical
consumers and the source norm aggregate; remove the import from the generic
operator-ideal aggregate. There is no forwarding module at the old path.
This fixes the previously recorded generic-to-source import-policy violation
by assigning the implementation to its mathematical owner, without moving the
paper's norm definition into the generic foundation or weakening the policy.

The preceding native-completeness migration compiled in the full default build
(21,035 jobs) and was committed immediately as `495f03d1a`.

### October 26: validation of the completed consumption checkpoint

TauCeti is pinned to accepted main
`b3de655482f7b86c77d8982566e5a73801fd64fa`, with its exact Mathlib/toolchain
inputs unchanged. The complete default build passed after each migration,
including the final source-module move (`53d8deb9b`, 21,035 jobs), with compiler
warnings treated as errors. `Challenge` and `DavisKahan.Audits.All` then passed
(20,809 jobs). The signature preflight matched full types and raw universe
signatures for all 42 implemented comparator targets; the three explicitly
absent solution targets remain declared skips, not completed obligations.
No full external comparator run is claimed.

The import-layer policy now reports zero violations, closing the previously
recorded generic/source ownership issue. The auxiliary local-source name-drift
scanner still reports the same 23 known findings involving imported APIs and
historical mappings; this checkpoint does not claim that scanner passes. No
aliases were introduced to satisfy it. Papers, visualizations, coordination
checkouts and standalone submission submodules were not modified.


### October 27: consume accepted polar adjoint identities

At the unchanged accepted TauCeti pin
`b3de655482f7b86c77d8982566e5a73801fd64fa`, the donor
`Polar/PartialIsometry.lean` now imports accepted `Polar/Bounded.lean`.
Delete the local `ContinuousLinearMap.modulus_adjoint` proof: its name
collided with the accepted theorem, whose displayed formula differs.
The two internal consumers, `modulus_adjoint_comp_polarPartial` and
`polarPartial_adjoint`, now use accepted `eq_polarFactor`,
`modulus_adjoint_comp_polarFactor` and `polarFactor_adjoint`, with local
proofs identifying the existing donor factor. No replacement public alias
is added. The wider donor-factor migration is not claimed complete.

This is direct consumption of accepted results, not evidence that the
accepted proof was adapted from DKPS. Existing donor/Spectra ancestry is
preserved in the source. A whole maintained-tree search found no external
consumer or census pin of the removed local formula. The name-drift scan
retains the same 23 previously recorded unrelated findings. Full default
and explicit Challenge build evidence is recorded in the research handoff.

## 2026-10-27: consume accepted almost-complex dimension necessity

During the real signed-root parity converse, the pinned accepted Tau Ceti
revision `b3de655482f7b86c77d8982566e5a73801fd64fa` was inspected directly.
`TauCeti/Geometry/Symplectic/Finrank.lean` already declares
`TauCeti.AlmostComplexStructure.even_finrank_real`, without a finite-dimensional
hypothesis. The local same-name finite-dimensional proof in
`ForTauCeti/Analysis/InnerProductSpace/OrthogonalComplexStructure.lean` is
retired; that module now imports and uses the accepted declaration directly.
Its genuine orthogonal existence converse, paired orthonormal construction
and compatible-metric facts remain local. The new real compatible-projection
theorem consumes this existing converse and the accepted dimension necessity.

This records direct consumption and removal of a duplicate, not a submission
or evidence of DKPS proof descent in the accepted theorem. Upstream integration
is verified by the actual pinned source; its PR and original proof ancestry
were not separately audited. The underlying complex-dimension parity fact is
classical. Mathematical attribution and the transport application are recorded
in [the unification note](../spectral-transport-unification.md), rows T1/T8.


## 2026-10-30: consume the accepted real spectral grid (SA-E32--E34)

**Upstream integration:** [TauCeti #18927](https://github.com/TauCetiProject/TauCeti/pull/18927), accepted main commit
[`3bd7882f07072fe6918ca2a50175cbca678f07de`](https://github.com/TauCetiProject/TauCeti/commit/3bd7882f07072fe6918ca2a50175cbca678f07de),
confirmed in the supplied TauCeti tree at
`463ab293070d4cb355d0a0e036469464070088bc`. Its implementation lives in
`TauCeti/Order/Interval/Set/RealGrid.lean` and
`TauCeti/MeasureTheory/Constructions/BorelSpace/Real.lean`, in the `Real`
namespace; the accepted source explicitly identifies the original Kitware DKPS
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/SpectralGrid.lean` as adapted
source. This is a source-backed **adaptation**, not an inference from the roadmap
node alone. It changes ownership from the partial-operator namespace to reusable
real interval and measure theory and strengthens the disjointness result to all
widths.

**Historical donor anchor:** DKPS `e4637c3919ae`,
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/SpectralGrid.lean`
(Kitware, Inc.; Jon Crall and Claude Opus 5; Apache-2.0). The six original
declarations are `TauCeti.LinearPMap.gridCell`, `.measurableSet_gridCell`,
`.pairwise_disjoint_gridCell`, `.iUnion_gridCell`, `.abs_le_of_mem_gridCell`,
and `.abs_sub_le_of_mem_gridCell`. They are now replaced, respectively, by
`Real.gridCell`, `Real.measurableSet_gridCell`, `Real.pairwise_disjoint_gridCell`,
`Real.iUnion_gridCell`, `Real.abs_le_of_mem_gridCell`, and
`Real.abs_sub_le_of_mem_gridCell`. The original proofs and names remain in Git
history and the extraction manifest's historical `source_declarations` field.

**Retirement scope:** Delete the six donor proofs/definition; update
`ForTauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralGrid` and its
`ForTauCeti.Analysis.InnerProductSpace.Sylvester.SpectralGap` consumer to import
and apply the accepted `Real` API directly. Retain four unmerged theorem
statements: `tsum_enorm_sq_specProjection_gridCell`,
`tsum_enorm_sq_adjoint_specProjection_gridCell`, `specProjection_comp_self`,
`exists_mem_spectrum_of_specProjection_ne_zero`. No public aliases are added.

**Build boundary:** the dependency-pin checkpoint and the subsequent
consumption change require focused and downstream Lean compilation in the live
checkout; this dated entry documents the proposed migration, not a fabricated
build result. The prior #18927 row in the October 21 historical table records
its then-open status and must not be read as current.


## 2026-10-31: consume accepted symmetric two-orientation Davis--Kahan (SSP-C24)

**Integration:** [TauCeti #19817](https://github.com/TauCetiProject/TauCeti/pull/19817),
accepted main commit [`140f78ce562fc8b1652cc184a409bf38a70cb81f`](https://github.com/TauCetiProject/TauCeti/commit/140f78ce562fc8b1652cc184a409bf38a70cb81f),
present in the supplied TauCeti main tree at `463ab293070d4cb355d0a0e036469464070088bc`.
The accepted source
`TauCeti/Analysis/InnerProductSpace/UnitarilyInvariantSeminorm/SinTheta/Symmetric.lean`
explicitly names the original DKPS `sinAngleOperator_perturbation_le` as adapted
source (Kitware / Apache-2.0; Jon Crall and GPT-6 for the accepted adaptation).
It provides the symmetric constant-one theorem for both projector difference
(`UnitarilyInvariantSeminorm.mul_map_sub_starProjection_le_map_sub`) and the
canonical full-space sine angle operator
(`UnitarilyInvariantSeminorm.mul_map_sinAngleOperator_le_map_sub`), with the two
opposite interval/exterior spectral-gap hypotheses. The upstream version uses
bounded operators and `Submodule.sinAngleOperator`, while the DKPS original used
linear maps, `TauCeti.sinAngleOperator`, and an explicit `0 < δ` assumption. The
upstream version also handles `δ ≤ 0`. This is a theorem-level proof adaptation
with broader scalar-gap scope, not merely a common roadmap number.

**Historical source:** DKPS `e4637c3919ae`,
`ForTauCeti/Analysis/InnerProductSpace/SinTheta/Perturbation.lean`; before its
extraction, `DavisKahan/FiniteDimensional/SinTheta/Perturbation.lean` (see the
manifest's historical `source_module` and `source_declarations`). Copyright
2026 Kitware, Inc.; authors Jon Crall and GPT 5.6 High; Apache-2.0. The
original complete proof is recoverable with:
`git show e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/SinTheta/Perturbation.lean`.

**Retired maintenance:** Delete the local public theorem
`TauCeti.sinAngleOperator_perturbation_le`, its two private Ky Fan/compression
proof stages, and five private adjoint/subtype transport helpers used only by
that symmetric proof. No local forwarding theorem or staging alias is retained.
The original Part III source-facing name
`TauCeti.DavisKahan.FiniteDimensional.partIII_sinTheta_angleOperator_uiNorm`
now aliases the **accepted upstream**
`UnitarilyInvariantSeminorm.mul_map_sinAngleOperator_le_map_sub` directly. The
original local theorem and its eight retired local declarations remain indexed
in the extraction manifest's historical provenance; the upstream accepted
module remains responsible for the reusable mathematics.

**Preserved:** The distinct directed/one-sided `sinTheta_perturbation_le`,
`sinTheta_perturbation_le_of_orderedGap`, operator-norm interval gap, Frobenius
spectral-distance theorem, `frobenius_sinTheta_le`, `kyFan_sinTheta_le`, and
other spectral-distance results are not covered by SSP-C24 and remain local.
The planar sharpness theorem remains and its documentation now identifies the
accepted theorem as the target of its constant-one equality. The previous
source name appears in historical documentation only.

**Validation boundary:** This entry records source comparison and a proposed
upstream-consumption change, not a local Lean compilation. With the accepted
TauCeti pin, run `lake exe cache get` before focused builds of
`ForTauCeti.Analysis.InnerProductSpace.SinTheta.Perturbation`,
`DavisKahan.Sources.DavisKahan1970.PartIII`,
`DavisKahan.FiniteDimensional.Sharpness`, and finally the default project
build. Commit only after those pass.

## 2026-10-31: retire the parallel finite principal-tangent definition

**Upstream owner:** `Submodule.principalTangents` in
`TauCeti/Analysis/InnerProductSpace/Projection/Acute.lean`, accepted in
[TauCeti #16645](https://github.com/TauCetiProject/TauCeti/pull/16645)
(2026-10-15). The accepted source is present at pinned TauCeti
`463ab293070d4cb355d0a0e036469464070088bc`.

**Retired DKPS declaration:** `TauCeti.principalTangents` from
`ForTauCeti/Analysis/InnerProductSpace/AngleGeometry.lean`, historically
`DavisKahan/FiniteDimensional/Core/AngleGeometry.lean`. The exact original
statement and implementation can be recovered with:

`git show e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/AngleGeometry.lean`

The accepted definition and the donor definition each map the corresponding
principal angles through `Real.tan`, with the same zero-padded `Finsupp` result.
The finite Davis--Kahan Ritz, graph-operator, canonical-embedding, source
presentation and challenge/comparator consumers now use `(approximateSubspace X).principalTangents U`
directly, retaining the local sine-embedding bridge needed for isometric trial
coordinates. The redundant private contraction proof in the finite Ritz module
is also removed in favor of the existing donor
`sinThetaEmbedding_apply_norm_le` theorem.

**Important scope boundary:** [#19329](https://github.com/TauCetiProject/TauCeti/pull/19329)
subsequently added `Submodule.tanThetaMap` and its principal-tangent
singular-value identity. It does **not** justify deleting the DKPS map
`tanThetaEmbedding U X = S |C|⁺` or the corresponding residual inequalities:
these maps have different source coordinates and different actions, even
when their singular values agree. Those results remain in the donor until an
exact replacement is available. No forwarding alias is introduced, and no
independent upstream proof is attributed to DKPS solely because it overlaps
our formalization.


## 2026-10-31: consume native coisometry singular-value padding

**Accepted source:** `TauCeti/Analysis/InnerProductSpace/SingularValues.lean` at
TauCeti `463ab293070d4cb355d0a0e036469464070088bc` defines
`LinearMap.singularValues_linearIsometry_comp` and
`LinearMap.singularValues_comp_adjoint_linearIsometry`. They preserve the exact
zero-padded singular-value sequence on postcomposition by an isometric embedding
and precomposition by its adjoint. These are the same statements as the DKPS
`TauCeti.singularValues_linearIsometry_comp` and
`TauCeti.singularValues_comp_adjoint_linearIsometry`, respectively, with
the second theorem taking its arguments in the opposite order.

**Historical donor:** `ForTauCeti/Analysis/InnerProductSpace/RectangularSingularValues.lean`
at DKPS commit `e4637c3919ae` (original `ForMathlib` extraction entry,
introduced by commit `82d20de`; Kitware 2026, Jon Crall, GPT-5.6 High,
Claude Fable 5; Apache-2.0). Recover with:

`git show e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/RectangularSingularValues.lean`

**Retired maintained mathematics:** The original DKPS proof of
`LinearMap.singularValues_adjoint` and its pointwise
`LinearMap.singularValues_adjoint_apply` wrapper; the DKPS postcomposition-isometry and
coisometry-padding theorems; the proof-only
`LinearIsometry.adjoint_eq_zero_of_mem_orthogonal`; and the private padded
orthonormal-basis / zero-eigenvalue argument used solely by the coisometry proof.
Their pre-retirement statements and implementation remain recoverable in Git;
`source_declarations` in the extraction manifest records the retired public names.

**Updated consumers:** Principal-angle embeddings, coordinate sine/cosine
embeddings, singular-value majorization and UI-seminorm transports, and the
planar zero-extension used in Davis--Kahan sharpness examples and the
sandwich-majorization proof now use the accepted `LinearMap` theorems directly. The rectangular Gram/eigenspace
comparison results and the genuine Ritz-residual tangent bounds are retained.
This is direct use of accepted APIs, not a claim that TauCeti adapted its
proofs from DKPS.

**Build boundary:** Source-to-API and reference checks support the retirement,
but do not substitute for Lean compilation. After `lake exe cache get`, build
`ForTauCeti.Analysis.InnerProductSpace.RectangularSingularValues`, the updated
principal-angle / coordinate-embedding / UI-seminorm consumers,
`DavisKahan.FiniteDimensional.DirectRotation.ComplexTraceAssembly`, and the
repository default targets before committing.


## 2026-10-31: retire the C-star spectral-interval donor and unused singular-system proofs

**Whole-module retirement — norm versus real spectrum.** The DKPS module
`ForTauCeti/Analysis/CStarAlgebra/SelfAdjointGapInverse.lean` (Kitware, Jon Crall,
Claude Fable 5; Apache-2.0) contained the theorem
`TauCeti.IsSelfAdjoint.norm_le_iff_spectrum_subset_Icc`:
for self-adjoint `a` and `0 ≤ r`, `‖a‖ ≤ r` iff `spectrum ℝ a ⊆ Set.Icc (-r) r`.
The identical statement is accepted as
`IsSelfAdjoint.norm_le_iff_spectrum_subset_Icc` in
`TauCeti/Analysis/CStarAlgebra/SelfAdjointGapInverse.lean`,
[TauCeti #21259](https://github.com/TauCetiProject/TauCeti/pull/21259),
main commit `9af2e53076bedeb7ae6d0cdddb5f0057a1f66e52` (2026-10-30).
The accepted proof uses the real spectral-radius theorem; it is not represented here as a
port of the donor proof using continuous functional calculus. The earlier DKPS
spectral-gap inverse result was adapted in
[TauCeti #13872](https://github.com/TauCetiProject/TauCeti/pull/13872).

The entire local C-star module is deleted. Five direct importers use the native
TauCeti module; four theorem calls in the tangent/Riccati/Sylvester proofs
use the root `IsSelfAdjoint` name. The original source and transformation
history remain recoverable from donor revision `e4637c3919ae804c3f2ffd3356dd3d6132432d04`,
`ForTauCeti/Analysis/CStarAlgebra/SelfAdjointGapInverse.lean`; its provenance
header records earlier `ForMathlib` development at `fc38eb4`. The manifest
retains the historical declaration names and the accepted replacement.
There is no forwarding module or forwarding theorem.

**Partial local singular-system retirement.** The following four DKPS declarations
in `ForTauCeti/Analysis/InnerProductSpace/Singular/System.lean` no longer have
maintained source consumers: `TauCeti.selfCompAdjoint_apply_leftSingularVector`,
`TauCeti.singular_reconstruction`, `TauCeti.eq_sum_singularValue_rankOne`, and
`TauCeti.exists_orthonormalBasis_extending_leftSingularVector`. The accepted
`TauCeti/Analysis/InnerProductSpace/SingularValues.lean` provides, respectively,
`LinearMap.self_comp_adjoint_leftSingularVector`,
`LinearMap.apply_eq_sum_singularValues_smul`,
`LinearMap.eq_sum_singularValues_smul_rankOne`, and
`LinearMap.exists_orthonormalBasis_apply_eq_leftSingularVector`. The final theorem
upstream even chooses a compatible indexed codomain basis, stronger than the
original set-range inclusion. The finite singular expansion uses the same
ordered eigenbasis and normalized left vectors, with scalar factors grouped
differently. No maintained proof relies on the four retired names; the stale
reference in `DavisKahan/Explorations/Historical/SourceUnitaryInvariantNormFanDominance.lean`
is kept as historical text because that file is explicitly not a build target.

The still-used local definitions and singular relations are intentionally retained;
this change does not erase the genuine Ritz-residual and coordinate tangent results.
The original complete singular-system source is preserved in donor revision
`e4637c3919ae804c3f2ffd3356dd3d6132432d04`,
`ForTauCeti/Analysis/InnerProductSpace/Singular/System.lean` (earlier origin
`82d20de`, Kitware, Jon Crall, GPT-5.6 High, Claude Fable 5; Apache-2.0).
The TauCeti singular-system implementation is identified as overlapping accepted
mathematics, not asserted to be copied from DKPS.


## 2026-10-31: consume accepted native matrix rank factorization

**Full donor-module retirement (MSS-A08).** The 301-line
`ForTauCeti/LinearAlgebra/Matrix/RankFactorization.lean` is deleted from
maintained DKPS sources. Original proof code is preserved in repository history
at `e4637c3919ae:ForTauCeti/LinearAlgebra/Matrix/RankFactorization.lean`,
tracing earlier to `7bc63b8` in the former `ForMathlib` staging layer. The original
Kitware development is attributed to Jon Crall and Claude Fable 5 (Apache-2.0).

The accepted TauCeti replacements at pin `463ab293070d` are:

- `TauCeti/LinearAlgebra/Matrix/Rank.lean`: `Matrix.exists_eq_mul_fin_rank`
  (originally `TauCeti.Matrix.exists_eq_mul_rank`),
  `Matrix.exists_eq_mul_of_rank_le`, and `Matrix.rank_le_iff_exists_eq_mul`;
  accepted as part of [#14510](https://github.com/TauCetiProject/TauCeti/pull/14510),
  main commit `2e37076eb3` (2026-10-11). The native implementation uses
  linear-map/basis factorization and accepts arbitrary row index types.
- `TauCeti/LinearAlgebra/Matrix/Rank/Factorization.lean`:
  `Matrix.exists_unit_eq_mul_of_rank_factorization` generalizes the original
  `TauCeti.Matrix.exists_units_eq_mul_of_rank_factorization` from `Fin r` to
  an arbitrary finite intermediate index type; adapted with direct DKPS source
  attribution in [#13475](https://github.com/TauCetiProject/TauCeti/pull/13475),
  main commit `1d10f2719b` (2026-10-16).
- `Matrix.rank_left_factor_eq`, `Matrix.range_left_factor_eq` (native `Rank.lean`)
  and `Matrix.exists_mul_eq_of_range_le`,
  `Matrix.mul_left_cancel_of_mulVec_injective` (native `Range.lean`) replace
  the donor's proof-only lifting, rank/range, and cancellation machinery.

The still-unmerged result in
`ForTauCeti/LinearAlgebra/Matrix/PosDef.lean` (rank-constrained positive
semidefinite Gram realization) is **retained**, with its rank-factorization
step now calling `Matrix.exists_eq_mul_of_rank_le` directly. The paired rank
challenge's independent conformance statement and its leaderboard now use
TauCeti's native `Matrix` namespace and the renamed exact-rank theorem.
No forwarding alias is kept in `ForTauCeti`. The module-plan seed and
manifest staging reference are removed, and the manifest's historical record
retains the original declaration names and new destinations.

**Build boundary:** Source-reference and archive checks are not Lean
compilation. In the live checkout, run `lake exe cache get`, build
`ForTauCeti.LinearAlgebra.Matrix.PosDef` and the challenge modules, then
run the repository default `lake build` before committing this deletion.


## 2026-11-01: consume native entrywise matrix eigenvalue bounds

**Full donor retirement (MSS matrix spectral bounds).** Delete the 80-line
`ForTauCeti/Analysis/Matrix/EntrywiseEigenvalue.lean` module after migrating its sole
source importer `RoadmapBridge.OperatorTheory` to the accepted
`Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le`. The donor theorem was
`TauCeti.Matrix.abs_eigenvalues₀_sub_le_of_entry_le` for `Fin n` matrices; the
accepted result works for arbitrary finite index types (including empty types)
and has the same numerical coefficient. `Fintype.card_fin` transports the bound.

The accepted TauCeti result is in
`TauCeti/Analysis/Matrix/Eigenvalues.lean`, [PR #15222](https://github.com/TauCetiProject/TauCeti/pull/15222),
main commit `20f931816c` (2026-10-12), present at the pinned revision
`463ab293070d`. The DKPS original is recoverable at
`e4637c3919ae:ForTauCeti/Analysis/Matrix/EntrywiseEigenvalue.lean`; its
earlier `ForMathlib` introduction was `2356fd0` (Jon Crall, Claude Opus 4.8;
Apache-2.0, Kitware, Inc.). The statements overlap mathematically; this
entry does not assert the TauCeti proof was copied from DKPS.

**Partial retirement of spectral measurability donor.** Remove
`TauCeti.Matrix.abs_eigenvalues₀_le_of_entry_le` and the one-sided
`TauCeti.Matrix.eigenvalues₀_le_of_entry_le` from
`ForTauCeti/Analysis/Matrix/SpectralFunctionMeasurable.lean`.
The native `Matrix.IsHermitian.abs_eigenvalues₀_le_of_entry_le` supplies the
stronger statement; the one-sided estimate follows from `le_abs_self`. Update
`Acharyya2025.ManifoldCondition`, `DkpsQuench2026.Spectral.Regularity`, and
`Helm2025.AcharyyaBridge` to consume it directly. The original local proofs
remain recoverable from the same donor revision `e4637c3919ae`, tracing the
measurability module's initial `ForMathlib` source `82989e1` (Jon Crall,
Claude Fable 5, Claude Opus 4.8; Apache-2.0).

The remaining matrix spectral measurability definitions, spectral projection
construction, and statistical/paper-facing conclusions are **not** removed.
No forwarding aliases are introduced. The extraction manifest and module plan
record the source retirement; these are independent from compilation evidence.

## 2026-11-01: retire the independently implemented finite-mean and centered-scatter donor

**Full donor retirement (MSS-C06--C14).** Remove the 273-line
`ForTauCeti/Probability/Moments/CenteredScatter.lean` and migrate its only maintained
Lean importer, `DkpsQuench2026/Spectral/GramSpectrum.lean`, to
`TauCeti.Analysis.Convex.FiniteMean` and
`TauCeti.Analysis.InnerProductSpace.CenteredScatter`. The Quench spectral-floor
and centered-augmentation results remain; their statements do not change.

The original Kitware donor was authored at `fc38eb4` in
`ForMathlib/Analysis/InnerProductSpace/CenteredScatter.lean` (Jon Crall,
GPT-5.6 High, Claude Fable 5; Apache-2.0), and its complete pre-retirement
source is recoverable from
`e4637c3919ae:ForTauCeti/Probability/Moments/CenteredScatter.lean`. The
original declarations and exact accepted replacements are recorded in the
`extraction-manifest.json` record. The original DKPS statement uses `Fin n`;
TauCeti's replacement works over an arbitrary finite index type.

**Independent upstream mathematics, not proof descent.**
[#15445](https://github.com/TauCetiProject/TauCeti/pull/15445), accepted on
TauCeti `main` as commit `819340e91e33bd6aeb480d520f39308421e08c67`,
**explicitly states that its implementation was independent of the DKPS bulk
port #13876**. The commit is an ancestor of the pinned TauCeti main
`463ab293070d4cb355d0a0e036469464070088bc`. Do not count this as a DKPS proof
port. It supersedes the local implementation, so there is no reason to
continue maintaining the duplicate.

The Quench proof now uses `finiteMean_eq_inv_smul_sum`,
`re_inner_centeredScatter_apply_self`, and
`re_inner_centeredScatter_snoc_apply_self`. No replacement adapters,
forwarding aliases, or new theorem statements are introduced. The remaining
SampleMean, Variance, and matrix-concentration donors are not affected.

**Build boundary:** Source inspection and fresh ZIP extraction do not certify
Lean compilation. In the live checkout, build
`DkpsQuench2026.Spectral.GramSpectrum` and the default `lake build` before
committing the deletion.


## 2026-11-01: consume SSP-C09/C10 bounds, retain the broader pointwise donor

**Bounded-operator consumption (14 donor lines plus 26 consumer lines retired).**
`ForTauCeti/Analysis/InnerProductSpace/SinTheta/OperatorNorm.lean` now imports
`TauCeti.Analysis.InnerProductSpace.Projection.Block` directly. Its two
coercivity/upper-bound steps use
`ContinuousLinearMap.le_re_inner_reducedExtension_self` and
`ContinuousLinearMap.re_inner_reducedExtension_self_le`, replacing the private
`re_inner_reducedExtension_self'` wrapper and its repeated Pythagorean algebra.
The public theorem `exists_isSymmetric_comp_sub_comp_eq`, its two coercivity
bounds, its Sylvester residual identity, and downstream sin-Θ results retain
their original statements. The local `norm_sq_eq_starProjection_add_sub`
helper is retired: `Submodule.norm_sq_eq_add_norm_sq_starProjection` is
available upstream and used by the native form-bound proofs.

**Genuinely remaining statement.** The donor module stays in the tree, with its
`TauCeti.re_inner_reducedExtension_self` theorem. Unlike the accepted bounded
`ContinuousLinearMap` result, it assumes only an arbitrary
`R : E →ₗ[𝕜] E`, without continuity or finite-dimensionality. This is
strictly broader in carrier scope and is not claimed to be upstreamed. The
last maintained consumer happens to convert finite-dimensional maps to bounded
maps, so it can use the accepted API directly without requiring a new adapter.

**Provenance.** [TauCeti PR #19277](https://github.com/TauCetiProject/TauCeti/pull/19277)
explicitly identifies the maintained Kitware DKPS
`ForTauCeti/Analysis/InnerProductSpace/ReducedExtension.lean` as the source
for its accepted bounded reduced-extension mathematics. Integration commit
`ca1eac22f582487d71706084aee719436b098186` is an ancestor of pinned main
`463ab293070d4cb355d0a0e036469464070088bc`. The original DKPS donor at
`e4637c3919ae` is attributed to Jon Crall and Claude Opus 5 (Apache-2.0).
TauCeti `Projection.Block` separately credits the Spectra Formalization
Project for the broader projection-block development. Both provenances are
retained without claiming the proofs were copied verbatim. See the existing
`extraction-manifest.json` for source declarations and replacement mapping.


## 2026-11-01: near-isometry polar factorization consumes independent TauCeti #16127

**Retired private implementation, retained paper-facing statements.** The
maintained donor `ForTauCeti/Analysis/InnerProductSpace/NearIsometry.lean`
previously reconstructed the modulus and unitary polar factor using a custom
real orthonormal eigenbasis, diagonal operators, and inverse-square-root
coordinates. Its private lemmas for diagonal arithmetic, spectral estimates,
Gram eigenbasis construction, and isometry extension have no remaining
consumers and are now removed.

The same public factorization theorem
`TauCeti.LinearMap.exists_linearIsometryEquiv_comp_polarFactor` is proved by
taking `S = M.operatorAbs` and `W` from the accepted
`LinearMap.exists_linearIsometryEquiv_comp_operatorAbs_eq`, with
`LinearMap.isSymmetric_operatorAbs`, `LinearMap.operatorAbs_sq`, and
`LinearMap.norm_operatorAbs_apply_sub_le`. The original sharp estimate and
historical factor-two variants retain their statements for Acharyya and
challenge consumers; there is no new TauCeti forwarding API.

**Scope and lineage.** [PR #16127](https://github.com/TauCetiProject/TauCeti/pull/16127)
provides the finite-dimensional `RCLike` unitary polar construction and the
modulus estimate, strictly generalizing the real-specific algebraic foundation
used here. Its integration commit `2b69ec4d36` is in the pinned TauCeti main
snapshot `463ab293070d`. The PR *explicitly calls its proof independent* of the
DKPS donor; it must not be counted as a DKPS proof port. The historical donor
was introduced in Davis--Kahan commit `fc38eb4` for Jon Crall, developed by Claude Fable 5
and Claude Opus 4.8, then redesigned by Claude Opus 5 (Kitware, Apache-2.0).
The original reconstruction is present in donor revision `e4637c3919ae`.
The local five public declarations are preserved, and their original naming
and source history remain in `extraction-manifest.json`.

## 2026-11-01: SA-B02 consumes the accepted one-measure continuous-approximation theorem

**Removed donor implementation.** In
`ForTauCeti/Analysis/InnerProductSpace/BorelCalculus/Polarization.lean`,
`TauCeti.BorelCalculus.exists_continuous_integral_norm_sub_le` was the
one-measure L¹ approximation of an integrable complex-valued function on the
compact operator spectrum. Its local proof is now deleted; direct consumers
in `BorelCalculus/Operator.lean` and `BorelCalculus/Multiplicative.lean`
apply `ν.exists_continuous_integral_norm_sub_le` from
`TauCeti.MeasureTheory.Function.ContinuousApproximation`. The accepted
`MeasureTheory.Measure.exists_continuous_integral_norm_sub_le` is the same
estimate for **any** compact metric Borel space, not only an operator spectrum.
No local compatibility alias was retained.

**Lineage.** [TauCeti #18907](https://github.com/TauCetiProject/TauCeti/pull/18907)
(SA-B02) explicitly states that its approximation proof was **adapted from**
the maintained Kitware DKPS donor module. Its integration commit is
`254557afab32f37a4214172559f7849c801f5ba3`, included in pinned TauCeti
`463ab293070d4cb355d0a0e036469464070088bc`.
Original donor revision `e4637c3919ae` retains Kitware's Apache-2.0
copyright and authors Jon Crall and Claude Opus 5. The full original
`source_declarations` list remains in `extraction-manifest.json`.

**Scope retained in DKPS.** The polarized integral `pair`, `pair_of_continuous`,
`norm_integral_sub_integral_le`, `norm_pair_sub_pair_le`, `pairVectors`, and
`diagMeasure_le_sum` remain local, as do downstream Borel-calculus constructions.
This consumption does not claim that those results have migrated to the accepted
general approximation theorem.


## 2026-11-01: MSS-C01 uncentered Chebyshev consumption

**Full 83-line donor retirement.** Remove
`ForTauCeti/Probability/Moments/Variance.lean` (originally
`ForMathlib/Probability/Moments/Variance.lean`) and migrate the maintained
Quench, Acharyya, and probability-challenge consumers from
`TauCeti.meas_gt_le_ofReal_integral_sq_div_sq` to
`TauCeti.meas_gt_le_div_sq_of_integral_sq_le` in
`TauCeti.Probability.Moments.Chebyshev`. The accepted theorem gives the same
uncentered event bound from integrability and `∫ Y² ≤ v`, but it needs no
`IsProbabilityMeasure` instance and takes arguments in the order
`(integrability, moment bound, positive threshold)`. The paper-facing
`Acharyya2024.Probability.meas_gt_le_ofReal_secondMoment_div_sq` remains with
its original theorem type and uses the accepted result directly. No new alias
or substitute proof is introduced in `ForTauCeti`.

**Distinct mathematical lineage.** The historical Kitware donor was introduced
at Davis--Kahan commit `56f7495`, authored by Jon Crall and Claude Fable 5,
Apache-2.0; its original implementation is recoverable in donor revision
`e4637c3919ae:ForTauCeti/Probability/Moments/Variance.lean`.
[TauCeti PR #15962](https://github.com/TauCetiProject/TauCeti/pull/15962)
(MSS-C01--C05), integrated as
`8c6d1312b675b1443cb85c6de6dff4b8b8ba93c4`, **explicitly says its
implementation was written independently of the DKPS bulk port #13876**.
This is replacement by accepted mathematics, **not** a DKPS proof port.
The separate `ForTauCeti/Probability/Moments/SampleMean.lean` still contains
local finite-sample proofs and remains available for subsequent migration.


## 2026-11-01: MSS-C02--C05 sample-mean donor consumption

**Complete donor retirement.** Remove
`ForTauCeti/Probability/Moments/SampleMean.lean`, the 275-line historical Kitware
`ForMathlib` sample-mean implementation, and migrate its direct Acharyya and Quench
consumers to `TauCeti.Probability.Moments.SampleMean`. The four retired declarations
are `TauCeti.integral_sq_scaledSum_sub_of_pairwise_indep`,
`TauCeti.integral_norm_sq_average_sub_eq_sum`,
`TauCeti.integral_norm_sq_average_sub_of_iid`, and
`TauCeti.integral_norm_sq_average_sub_le_of_bound`.

**Accepted replacements.** The scalar identity uses
`TauCeti.integral_finiteMean_sub_sq`; the vector identity uses
`TauCeti.integral_norm_finiteMean_sub_sq`; the identical-error and uniformly
bounded cases are supplied respectively by
`TauCeti.integral_norm_finiteMean_sub_sq_of_forall_eq` and
`TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le`. The accepted API
expresses the mean as `TauCeti.finiteMean`; DKPS call sites rewrite it by
`TauCeti.finiteMean_eq_inv_smul_sum` and instantiate the nonempty `Fin r` index
from the already-assumed positive sample count. The upstream vector theorem
works for any complete real inner product space, strictly beyond the donor's
finite-dimensional space assumption. Acharyya2024's coordinate-to-Bochner
mean bridge and original paper statements are retained. Both Quench scalar
spectral regularity estimates and the evaluation/raw-response moment bounds
use upstream theorems directly. The generic SampleMeanMSE comparator fixture
and runner entry are retired: they compare the removed generic donor to its
own copied statements, while the unchanged Acharyya/Quench statements exercise
the accepted replacement at the paper boundary. They impose no stronger
mathematical contract. The original fixture is recoverable from Git history.

**Lineage.** The DKPS donor was introduced at Davis--Kahan commit `e9379f2`,
with original authors Jon Crall and Claude Opus 4.8, Copyright 2026
Kitware, Inc., Apache-2.0. The last donor implementation is recoverable at
`e4637c3919ae:ForTauCeti/Probability/Moments/SampleMean.lean` (and its
original namespace/file in the prior Davis--Kahan history).
[TauCeti #15962](https://github.com/TauCetiProject/TauCeti/pull/15962),
integration commit `8c6d1312b675b1443cb85c6de6dff4b8b8ba93c4`,
**explicitly identifies its implementation as independent of the DKPS bulk
port #13876**. The PR's MSS-C01--C05 scope includes the uncentered
Chebyshev theorem consumed in the preceding batch; this batch consumes
MSS-C02--C05, not any unmerged higher-moment or matrix concentration work.

## 2026-11-01: consume the accepted singular system and Moore–Penrose construction

The remaining `ForTauCeti/Analysis/InnerProductSpace/Singular/System.lean`
implementation is retired. Its ordered right Gram eigenbasis and normalized
left vectors coincide with the definitions accepted in
[TauCeti #13967](https://github.com/TauCetiProject/TauCeti/pull/13967), integration
`2aa5bee4a1a6ffac8becf3c118884b2ab9cf9486`. Consumers use
`LinearMap.rightSingularBasis`, `leftSingularVector`,
`adjoint_comp_self_rightSingularBasis`, `apply_rightSingularBasis_eq_zero_iff`,
`apply_rightSingularBasis`, `orthonormal_leftSingularVector`,
`norm_apply_rightSingularBasis`, and `adjoint_leftSingularVector` directly.
The last relation upstream covers zero singular values too. This completes the
partial retirement recorded on October 31; its four earlier replacement
mappings remain in the manifest. The principal-plane, trial-coordinate,
double-angle, and finite-source arbitrary-Hilbert-codomain mathematics remains.

`ForTauCeti/Analysis/InnerProductSpace/MoorePenroseInverse.lean` now uses the
accepted `LinearMap.moorePenroseInverse` and `LinearMap.IsMoorePenroseInverse`
from [#13805](https://github.com/TauCetiProject/TauCeti/pull/13805), integration
`0edbdff64319599032f45b534ae7de31b86c3b21`. The local construction, four
Penrose proofs, uniqueness, adjoint compatibility, injective case, and their
coordinate proof machinery are removed. Consumers use the accepted predicate's
fields and `moorePenroseInverse_comp_of_injective`. The donor retains the two
self-adjoint commutation extensions and the kernel-inclusion factorization;
these results are absent from the pinned accepted API. Their carrier is the
accepted inverse, with no compatibility definition or forwarding alias.

Both integrations are ancestors of pin `463ab293070d`. Neither PR supplies
evidence that its proof was adapted from DKPS; record mathematical replacement,
not proof descent. Historical Kitware Apache-2.0 source remains at
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/Singular/System.lean`
(introduction `82d20de`, Jon Crall, GPT-5.6 High, Claude Fable 5) and
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/MoorePenroseInverse.lean`
(introduction `caa0966`, Jon Crall, GPT-5.6 Thinking). The manifest preserves the
original declarations, including those removed by the earlier partial retirement.

## 2026-11-01: retire the rectangular Fan-dominance proof engine

`UnitarilyInvariantSeminorm/Majorization.lean` retains only the Sylvester
coefficient-mass budget and its nonnegative scaling theorem. The coordinate
unitary-extension, diagonal-lift, SVD-transport, transfer-descent, convex-hull
norm comparison, and bounded-factor implementations are removed. The retained
budget proof scales a unit-mass certificate supplied by TauCeti, rather than
reconstructing a convex combination. The donor's linter override is removed.

The accepted replacements, both in pin `463ab293070d`, are:

- [#14308](https://github.com/TauCetiProject/TauCeti/pull/14308), integration
  `9de0d666098a9ef046dbb7ce3384f0e63af2980c`:
  `LinearMap.mem_twoSidedUnitaryOrbitHull_iff_kyFanSum_le`,
  `UnitaryOrbitCertificate.exists_mass_eq_one_of_mem_twoSidedUnitaryOrbitHull`,
  `UnitarilyInvariantSeminorm.map_le_of_mem_twoSidedUnitaryOrbitHull`, and
  `map_le_of_kyFanSum_le`.
- [#14662](https://github.com/TauCetiProject/TauCeti/pull/14662), integration
  `38596bb4395faa26cd9c2ede1df65b5e67aeaa0b`: `map_comp_le_left` and
  `map_comp_le_right`. These also allow negative factor-bound constants,
  strictly extending the retired nonnegative-constant statements.

Paper-facing Ky Fan statements retain their finite-prefix presentation;
consumers translate with `kyFanSum_eq_linearMap_kyFanSum`. The block-sum norm
comparison uses `LinearMap.prodMap_withLpMap_mem_twoSidedUnitaryOrbitHull`.
The existing challenge dependency audit now names the accepted leaves.
No forwarding Fan-dominance theorem remains in `ForTauCeti`.

The original source is preserved at
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/UnitarilyInvariantSeminorm/Majorization.lean`,
with Jon Crall / Claude Fable 5, Kitware copyright, and Apache-2.0 attribution;
the API unification at `bf84b6ff1` credits GPT-6 Astra. The existing manifest
preserves the retired declarations. The accepted Fan-dominance and gauge proofs
are not claimed to be DKPS adaptations. Their use of the DKPS-adapted
seminorm/certificate API from #14241 is **transitive reuse**, not descent of the
Fan-dominance proof itself. The still-local budget extension is not marked
accepted upstream.

## 2026-11-01: canonical unbounded resolvents and Cayley consumers

Deleted `ForTauCeti/Analysis/Normed/Operator/Resolvent/Unbounded.lean`
(484 lines) and `LinearPMap/SelfAdjointResolvent.lean` (349 lines).
All maintained inverse, resolvent-set, shift identity, Neumann, bounded-operator
bridge, Cayley, spectral-measure, and real/complexification consumers now use
accepted root `LinearPMap` / `IsSelfAdjoint` APIs. Local/root inverse conversions
and the paper-side real-set equivalence are removed. Pure spectral symbols take
the operator rather than a vacuous proof argument. General-field mathematical
scope is preserved.

The accepted core is broader: topological modules for the algebraic foundation,
and `HasSummableGeomSeries` rather than ambient completeness for perturbations.
Its integrations, all ancestors of pin `463ab293070d`, are
[#12771](https://github.com/TauCetiProject/TauCeti/pull/12771)
`83eb0f7fbeb835397951914067a0b6fc359cf914`,
[#14357](https://github.com/TauCetiProject/TauCeti/pull/14357)
`711bc67a45daa2b57ba1539190a9daa15ac05613`,
[#14459](https://github.com/TauCetiProject/TauCeti/pull/14459)
`9c887749b7f41032d4ba21b2b637f083b75c91a4`, and
[#21914](https://github.com/TauCetiProject/TauCeti/pull/21914)
`2c980efea6aed36e84d620692293712b261d1a96`.
The donor was a generalized upstream copy, credited to Tau Ceti contributors
under Apache-2.0 at upstream `1b39d420ac84ed9a5a7d536ce19b37818ad29c39`;
no original Kitware proof contribution is claimed for that core.

Independent self-adjoint resolvent laws come from
[#14305](https://github.com/TauCetiProject/TauCeti/pull/14305),
`b9288156cab0e9acffe09889dbb4f42a1b7d63cd`; independent Cayley unitarity
and normality come from
[#15559](https://github.com/TauCetiProject/TauCeti/pull/15559),
`54252fb0e940e9de464fb187faa1ddf4fa69f7fc`. Their transitive use of
DKPS-adapted self-adjoint foundations is distinct from proof adaptation.
Native `LinearPMap.IsFormalAdjoint.norm_smul_sub_sq` and
`abs_im_mul_norm_le_norm_smul_sub` cover the complex shift estimates;
self-adjoint shift bijectivity covers the specialized closed/dense-range proof.
Separate `Shift` / `RealLowerBound` donors retain additional RCLike lower-bound
and orthogonality results. Historical source is
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/LinearPMap/SelfAdjointResolvent.lean`,
Jon Crall / Claude Opus 5, Kitware copyright, Apache-2.0. The deleted core is
recoverable at the same source commit under its former path. The existing
manifest preserves historical declaration names and source ancestry.

## 2026-11-01: retire lower-bound inversion and auxiliary analytic proofs

Deleted `LinearPMap/Shift.lean` and `LinearPMap/ResolventBound.lean` and removed
the injectivity, real-shift density, and inverse construction from
`RealLowerBound.lean`. Paper gap, form, Sylvester and free-beam consumers now
apply `IsSelfAdjoint.mem_resolventSet_of_norm_le` directly; `norm_sub_rev`
translates the opposite shift sign. The accepted RCLike theorem covers arbitrary
shifts, strictly extending the real-shift donor. Inverse norms use
`LinearPMap.IsResolventAt.norm_le_inv`. These are independent accepted
[#14305](https://github.com/TauCetiProject/TauCeti/pull/14305),
`b9288156cab0e9acffe09889dbb4f42a1b7d63cd`, with transitive reuse of adapted
self-adjoint foundations. The canonical `smulSub` and lower-bound closed/dense
range facts replace the unconsumed opposite-sign shift implementation.
`RealLowerBound` retains only the coercivity-to-norm estimate and its direct
canonical-inversion consequence; the mathematical estimate is not superseded.

The unused product/commutation specializations and one-direction spectral
mapping proof are subsumed by the canonical first resolvent identity and
`TauCeti.LinearPMap.notMem_spectrum_resolvent_iff` in
[#14486](https://github.com/TauCetiProject/TauCeti/pull/14486),
`bd5ca4d951ad85677e9b60deb0d11f13279fc37c`. The latter is an independent
both-directions theorem over topological fields/modules, broader than the
retired RCLike normed-space statement. No proof descent is claimed.
Historical Kitware Apache-2.0 sources are preserved at `e4637c3919ae` under
the deleted paths and `RealLowerBound.lean`, Jon Crall / Claude Opus 5;
`ResolventBound` introduction is `a58913e9e`. Later shift factoring at
`b95a44bea` credits GPT-6 Astra. The existing manifest retains original names.

Removed the duplicate `LinearPMap.IsClosed.mem_domain_of_tendsto` proof from
`GraphCore.lean`. Its accepted replacement in
[#13871](https://github.com/TauCetiProject/TauCeti/pull/13871),
`b73f7898d5854ded5adbc9fa738a8f150c039724`, explicitly adapts DKPS and
extends sequences in inner product spaces to arbitrary nontrivial filters over
topological modules. The Riccati consumer uses that accepted declaration.
`IsGraphCore`, `top`, and `ambient_approximation` remain: they express sequential
graph density without closedness, which cannot simply be identified with
Mathlib's `HasCore`. Source: `e4637c3919ae`, earlier `CommonCore.lean`,
Jon Crall, Kitware copyright, Apache-2.0.

Removed the determinant, adjugate and inverse measurability helpers from
`MeasureTheory/MatrixKernelSelection.lean`. Its approximants use the accepted
matrix `MeasurableInv` instance, `Measurable.inv`, and `Matrix.measurable_iff`.
Independent [#6967](https://github.com/TauCetiProject/TauCeti/pull/6967),
`42f6e23a92392ac7001bbda30dc71f3d38c20672`, covers arbitrary finite matrix
indices and suitable fields, with no invertibility hypothesis. The measurable
unit kernel-vector selection and pointwise kernel-projection limit remain;
they are not consequences supplied by that replacement. Historical source is
`e4637c3919ae:ForTauCeti/MeasureTheory/MatrixKernelSelection.lean`, introduction
`cf57b8201`, Jon Crall / Claude Fable 5, Kitware copyright, Apache-2.0.
All cited integrations are contained in pin `463ab293070d`.

## 2026-11-01: canonical finite polar factors and modulus comparisons

Retired the modulus and restricted-modulus polar construction from
`Polar/Decomposition.lean`. Direct rotations, principal planes, alignment,
intertwining unitaries, singular-subspace arguments and UI-seminorm consumers use
`LinearMap.operatorAbs` and `LinearMap.polarFactor` directly, with native
norm/kernel/range, factorization, commutation and adjoint facts. The accepted
factor supports rectangular RCLike maps; its adjoint law has no invertibility
hypothesis, strengthening the old square invertible result. The two modulus
bridges in `Polar/CFCBridge.lean` are deleted; callers use
`LinearMap.toContinuousLinearMap_operatorAbs_eq_cfcAbs` and
`toContinuousLinearMap_operatorAbs_eq_modulus` directly.

Accepted integrations, all in pin `463ab293070d` (independent implementations
unless noted otherwise):

- [#13940](https://github.com/TauCetiProject/TauCeti/pull/13940),
  `7b2a8f443f96040539e6479461b3325307ffb9bb`: finite positive square root/modulus.
- [#16086](https://github.com/TauCetiProject/TauCeti/pull/16086),
  `0a2aed9e3a73e222aadd47ef9a13c09b1c256385`: canonical rectangular polar factor.
- [#16450](https://github.com/TauCetiProject/TauCeti/pull/16450),
  `7d1da9ada3041f5e1e5d10884964da59fc89e5b9`: adjoint law and unitary extensions.
  Its integration explicitly says it does not copy or adapt the DKPS implementation.
- [#16523](https://github.com/TauCetiProject/TauCeti/pull/16523),
  `893678359b586eace5dfe8ce192eb8a725406cb6`: finite/bounded CFC comparison.
- [#20358](https://github.com/TauCetiProject/TauCeti/pull/20358),
  `f4a3266bdf016c565840d069c5db06eb5352ddd1`: finite/bounded modulus agreement.
  Jon Crall authored this direct bridge from accepted comparison lemmas; it does
  not copy the donor square-root uniqueness proof.

Retained selected square unitary APIs are used by direct rotations and alignment.
The singular-case choice now uses the accepted extension theorem instead of
reproving isometric extension. A selected unitary's kernel action is not
canonical; it is distinct from the canonical polar partial isometry. Extra
negation/normal-adjoint modulus identities and uniqueness against a competing
positive factor remain. The local functional-calculus comparison and bounded
polar-decomposition presentation use the native engine. No forwarding alias for
the retired modulus, polar factor or their core theorems remains.

Historical Kitware Apache-2.0 source is at `e4637c3919ae` under the two donor
paths, originating in `ForMathlib.Analysis.InnerProductSpace.PolarDecomposition`
at `3676b5559`, Jon Crall / Claude Opus 4.8. The manifest now records the
original declarations of both split modules rather than an empty inventory.
These replacements distinguish independent foundations from the Jon Crall-authored
accepted comparison bridge; no donor-proof descent is inferred.

## 2026-11-01: canonical finite symmetric functional calculus

Removed `TauCeti.selfAdjointFunctionalCalculus` and its duplicate core proofs.
All maintained consumers use `LinearMap.IsSymmetric.cfc` and accepted algebra,
eigenvector, positivity, norm, intertwining and commutant-preservation laws.
The defining spectral sums were proved equal with native `cfc_eq_sum` before
retirement. Independent [#13785](https://github.com/TauCetiProject/TauCeti/pull/13785),
`cb2fd0c03991250f6eea42030c41a3d025512cb8`, supplies the same arbitrary-symbol
RCLike calculus; it does not require symbol continuity. Indexed paper estimates
explicitly convert the native `HasEigenvalue` hypotheses through ordered
eigenvalues. The zero-dimensional case remains covered.

`SelfAdjointFunctionalCalculus.lean` retains coordinate vanishing, transfer
between two scalar symbols, and extraction of a preimage eigenvalue from an
eigenvector of `f(T)`: these are not supplied by the accepted module. Its short
dependent operator-congruence lemma is now `cfc_congr_operator`. The planar
paper's scalar-operator evaluation is private and follows directly from native
eigenvector action; the sole square-symbol calculation uses native multiplication
and identity laws. There is no forwarding calculus definition or core alias.

Deleted the rest of `Polar/CFCBridge.lean`, including `calculusStarAlgHom`, its
norm/identity/algebra proofs, and the globally continuous complex comparison.
Native `IsSymmetric.toContinuousLinearMap_cfc` from
[#16523](https://github.com/TauCetiProject/TauCeti/pull/16523),
`893678359b586eace5dfe8ce192eb8a725406cb6`, is stronger: arbitrary symbols and
RCLike scalars. The directed-tangent consumer also removes its duplicate private
`ContinuousOn` comparison and finite CFC eigenvector proof, applying accepted
`ContinuousLinearMap.cfc_apply_of_apply_eq_smul` directly. Its original source
hypotheses remain in the paper-facing statement. Unused symbol-extension helpers
and the finite bounded-polar presentation were proof support for the superseded
construction and are retired with it; canonical polar factorization and the
accepted modulus comparison cover their mathematical scope.

Historical sources are `e4637c3919ae` under the two donor paths: the calculus
originates at `caa0966`, Jon Crall / GPT-5.6 Thinking; the polar/CFC bridge at
`3676b5559`, Jon Crall / Claude Opus 4.8. Both retain Kitware copyright and
Apache-2.0 attribution in the manifest. No proof adaptation is inferred for
#13785 or #16523; the distinct Jon Crall-authored #20358 comparison bridge is
recorded above. All integrations are in pin `463ab293070d`.


## 2026-11-01: canonical bounded polar factors and injective-factor uniqueness

Retired the range-extension engine in `Polar/PartialIsometry.lean`:
`polarInitial`, `modulusCorestrict`, `polarInitialMap`, `polarPartial`,
`polarInitialIsometry`, `polarFinal` and their construction, kernel/range,
projection, factorization, adjoint, inverse and uniqueness proofs. The full
RCLike complete-space equality with the accepted factor was compiled before
removal using `ContinuousLinearMap.eq_polarFactor`. Maintained callers now use
`ContinuousLinearMap.polarFactor`, `(ker M)ᗮ` and `range.topologicalClosure`
directly. Polar intertwining uses native factorization uniqueness; the obsolete
`TauCeti.adjoint_comp_self_comp_modulus` support wrapper in
`PrincipalAngles/Equisingular.lean` is gone.

Accepted [#16936](https://github.com/TauCetiProject/TauCeti/pull/16936),
`3266a7a2637755febeecd0484d578678a508d44e`, is an ancestor of pin
`463ab293070d`. It constructs the factor through `factorThru`, rather than the
donor range-extension implementation. No direct donor proof adaptation is
claimed. Its partial-isometry dependency explicitly adapts Kitware proofs;
that is transitive reuse, not authorship of the canonical polar construction.
The donor now retains five additional commutant, negation and skew-adjoint
identities on the accepted factor. `Polar/Symmetry.lean` consumes these
negation/skew identities, removing its duplicate square specializations.

`Polar/Isometry.lean` also loses its inverse-defined
`polarIsometryOfIsUnitModulus` and `polarLinearIsometry`/`polarLinearIsometryEquiv`
factories. Reflection-tangent proofs use native norm preservation and a standard
isometry bundle. The retained modulus-invertibility criteria and sharp
pointwise/rectangular Gram perturbation bounds are now stated on the canonical
factor. They cover rectangular complex Hilbert spaces, whereas the accepted
`norm_sub_polarFactor_le` is an endomorphism bound. The old inverse constructor's
junk branch has no maintained consumer; no equality with the canonical factor
is claimed in that branch.

Finally, `Polar/Decomposition.lean` loses
`TauCeti.polarFactor_eq_of_isUnit_eq_comp_positive`. Finite direct rotation
applies `LinearMap.eq_polarIsometry_of_comp_eq` and
`polarIsometry_toLinearMap` directly. Accepted
[#16080](https://github.com/TauCetiProject/TauCeti/pull/16080),
`18681919170b67de8799d152b7a29a9a6a315889`, covers rectangular injective maps,
strictly beyond the old square invertible formulation. The later source
reference [#20360](https://github.com/TauCetiProject/TauCeti/pull/20360),
`3f89d482c31ad0fb4325394ea7ba001e7d65c8c1`, cites the donor statement;
a citation is not a claim of proof adaptation.

Historical sources remain at `e4637c3919ae` under the three donor paths.
`PartialIsometry` credits Jon Crall, Claude Opus 5 and OpenAI GPT-5.6 Sol;
`Isometry` credits Claude Opus 5; finite `Decomposition` credits Jon Crall and
Claude Opus 4.8 (introduction `3676b5559`). All carry Kitware copyright and
Apache-2.0. The manifest preserves original declaration names and distinguishes
retired construction from the retained quantitative and algebraic extensions.

Validation: focused polar, reflection-tangent, equisingularity, support geometry,
finite uniqueness and nuclear-duality builds passed. The full default
`lake build` passed (21529 jobs), followed by `lake build Challenge` (19769 jobs),
with no compiler or linter warnings.


## 2026-11-01: native orthonormal synthesis, overlap and principal cosines

Compiled the two defining correspondences before removing the local engines:
`TauCeti.familyIsometry hu = hu.synthesisMapIsometry`, and
`TauCeti.overlapOp hu hv = TauCeti.overlapOperator 𝕜 u v`.
Thus the previously scope-sensitive coordinate-overlap comparison is resolved
for these family operators. Native finite-index APIs include the donor's
`Fin d` case without changing the paper's mathematical scope.

Retired `familyMap` and its inner-product proof, `familyIsometry` and its
coordinate/single-vector proofs from `Gram/Matrix.lean`; the span/range
containment helper in `AlignedBasis.lean` is replaced by
`Orthonormal.range_synthesisMapIsometry`. All maintained callers, including
Acharyya2025 and the nested Yu–Wang–Samworth package, use the native synthesis
isometry. Approximate rigid-motion alignment remains in `Gram/Matrix`.

Retired `overlapOp`, its action/contraction/Frobenius proofs, and the duplicate
`cosPrincipalAngles`/`sinThetaSq` definitions and basic order, bounds, symmetry
and sum identities. Consumers use native overlap, principal cosines and squared
sine directly; finite sums use `Fintype.card_fin` and
`Fin.sum_univ_eq_sum_range` where necessary. Deleted the coordinate adjoint,
projection-factorization, span membership and coisometry forwarding helpers,
and the long cosine dictionary proof. The existing local-carrier cosine bridge
and rank-one statements in `AngleGeometry` now apply the accepted span and
singleton theorems directly; the finite double-angle caller does likewise.

Accepted integrations (each verified in pin `463ab293070d`):

- [#15120](https://github.com/TauCetiProject/TauCeti/pull/15120),
  `63ca9e2f2bac253526484a022e3bc0b557712c40`: canonical coordinate isometry,
  independently using native synthesis and Mathlib.
- [#13988](https://github.com/TauCetiProject/TauCeti/pull/13988),
  `6e9359613bce697ea5483673e3d46e96f4a6c881`: canonical range/adjoint extension.
  The integrated refactor removed its proposed parallel `familyIsometry` API;
  its final range proof uses Mathlib's linear-combination range machinery.
  This is not an unchanged DKPS-family implementation landing under another name.
- [#15340](https://github.com/TauCetiProject/TauCeti/pull/15340),
  `fe7e204a9aa8c36b52c6605c774166bc590b4498`: expressly independent overlap and
  principal-cosine development, not a port of DKPS.
- [#16582](https://github.com/TauCetiProject/TauCeti/pull/16582),
  `0df7c1368e4d208845ec50de86ccac8e042e31ca`: canonical span/cosine dictionary,
  singleton formula and isometric/coisometric padding. The integration uses the
  native frame factorization; no donor proof adaptation is asserted.

Historical source is `e4637c3919ae` under the three donor paths plus
`AngleGeometry.lean`. The coordinate family was introduced in `AlignedBasis`
at `75fdc44`, then moved to `Gram/Matrix` by `7295883b5`; `PrincipalAngles`
originates at `34319dc`. Original family/angle authors are Jon Crall and Claude
Opus 4.8; the surrounding Gram module credits Jon Crall and Claude Fable 5.
Kitware copyright and Apache-2.0 remain recorded. The manifest preserves the
original public declaration inventories, rather than replacing source names
with the new API names.

Importing the native frame API also exposes `TauCeti.gramOperator` for finite
families. Bounded-operator paper consumers explicitly qualify their existing
`ApproximationNumber.gramOperator`, preserving the original operator and avoiding
name shadowing; no new adapter is introduced.

The selected-polar cross-term identities remain distinct from TauCeti's
existentially chosen Procrustes family. Fin-indexed eigenblock enumeration,
projector-distance/largest-angle consequences and equal-rank sine-spectrum
arguments also remain for further comparison; this checkpoint does not claim
that every surrounding angle theorem is unmatched upstream. Explicitly adapted
native cross-block Frobenius proofs have separate provenance from #15340.

Validation: focused coordinate/angle, Yu–Wang–Samworth, finite double-angle,
Acharyya2025 and unbounded double-angle consumer builds passed. The full default
`lake build` and `lake build Challenge` passed without compiler or linter warnings.

## 2026-11-01: canonical submodule sequences and directed Frobenius sine

Retired the `TauCeti.principalCosines`, `principalSines`, `principalAngles`
and `AvoidsQuarterTurn` definitions in `AngleGeometry.lean`. Their defining
correspondences with the accepted `Submodule` APIs were compiled before
removal. All maintained papers and comparator statements now use those native
objects. Their symmetry/self proofs, the unused span/singleton forwarders and
local/native identity adapters are gone. The separate
`AvoidsQuarterTurnEmbedding` alias and its two proof-only exercises have no
maintained consumers; they retire with the old ambient predicate. The actual
trial-coordinate tangent and its Ritz-residual mathematics remain intact.

The accepted equal-rank `Submodule.principalSines_comm` also displaces the
entire complementary-Gram/polar-conjugation sine-spectrum engine in
`PrincipalAngles.lean`, including its coordinate and padding helpers. The
local `singularValues_operatorAbs` proof is replaced by the native linear-map
lemma. The projector-difference norm proof and its equal-length basis-selection
helper are replaced directly at paper callers by
`Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq`; the native
identity needs only finite-dimensional subspaces, without finite-dimensional
ambient space. The source largest-angle statement in `SharpDisplacement`
retains its original positive-dimension hypothesis and now uses native
`principalAngles_apply` and `principalSines_zero`.

Deleted the complete `SinTheta/Frobenius.lean` donor: definition,
characteristic equality and nonnegativity. All callers use
`Submodule.sinThetaFrobenius`; the old linear sine map agrees with the native
bounded map after its defining equation. The YWS complement identity and
arbitrary-spanning-family Frobenius bridge retain their paper statements with
direct native proofs. Their private ambient-basis extension construction is
retired. The rank-one Frobenius consequence uses the native spanning-family
projection formula. No forwarding donor module remains.

Accepted integrations, verified in pin `463ab293070d`:

- [#14677](https://github.com/TauCetiProject/TauCeti/pull/14677),
  `7fd5323416c03413b1fbc4c956b7bd7552b4d82c`: native principal sequences and
  equal-rank sine symmetry. The integration expressly says no prior
  formalization was followed. Its Gram-eigenspace multiplicity argument differs
  from the donor polar-unitary proof: independent replacement.
- [#16645](https://github.com/TauCetiProject/TauCeti/pull/16645),
  `3b449bc8628f565cf81e0129f4bd235e041d9f08`: quarter-turn avoidance and
  largest-sine/gap identities. Direct API consumption; no donor adaptation is
  inferred from overlapping statements.
- [#15983](https://github.com/TauCetiProject/TauCeti/pull/15983),
  `0b158be1c6578d63da36f4a1e8c585b3556e63e8`: the stronger equal-rank gap
  identity. Its direct finite-rank projection geometry replaces the local
  finite-ambient basis/singular-value symmetry route; no port lineage is claimed.
- [#16105](https://github.com/TauCetiProject/TauCeti/pull/16105),
  `c3db4e6a16cd44b70f6d21cd48ed50171f8ac588`:
  `LinearMap.singularValues_operatorAbs`. The accepted norm-invariance proof
  replaces the local Gram-equality proof; no direct adaptation claim is made.
- [#18985](https://github.com/TauCetiProject/TauCeti/pull/18985),
  `8f3309548f652e2dcad9f36c5642a1e5f4b0d2a0`: **explicitly adapted** DKPS
  Frobenius sine definition and basic API. This is direct proof/API lineage,
  distinct from independent #14677.
- [#20342](https://github.com/TauCetiProject/TauCeti/pull/20342),
  `93100a5ab2aab79794c6da85a98e8747aaa29591aab79794c6da85a98e8747aaa29591`: **explicitly adapted** DKPS
  cross-block and arbitrary-spanning-family Frobenius bridges. These general
  bridge lemmas replace the YWS proof support. Its population-gap theorem is
  only canonical-eigenbasis scope, so the stronger maintained arbitrary-ordered-
  eigenframe YWS theorem is not retired or weakened.

Historical donor sources are recoverable at `e4637c3919ae` under
`AngleGeometry.lean`, `PrincipalAngles.lean`, `Residual/AngleEmbedding.lean`,
`SinTheta/Frobenius.lean` and `YuWangSamworth2015/Core/Statistics.lean` in their
respective current source directories. `AngleGeometry`, `AngleEmbedding` and
YWS statistics credit Jon Crall / GPT 5.6 High; `PrincipalAngles` credits Jon
Crall / Claude Opus 4.8; Frobenius sine credits Jon Crall / GPT 5.6 Sol. The
latter and the YWS bridge were separated by
`6c7741125d3b025e7ac1ef2c13bf992711a9e1be`. All preserve Kitware copyright
and Apache-2.0. The redundant paper helper
`ComplexTraceOptimality.sin_principalAngles_eq_principalSines` is also retired
for `Submodule.sin_principalAngles`; its original Jon Crall / GPT-6 source is at
`da5b9cd731c91a893c8c04b5e1dad49ed0bb509f` under
`DavisKahan/FiniteDimensional/DirectRotation/ComplexTracePrincipalAngles.lean`.

Linear projection/angle-operator presentations and local acuteness remain for
the next representation slice; they are not classified as mathematically
unmatched merely because these consumers still use their old carrier.

Validation: focused native-sequence, Frobenius, YWS, counterexample, Ritz,
trace and Section 8 builds passed. The full default `lake build` and
`lake build Challenge` passed without compiler or linter warnings.

## 2026-11-01: native acuteness and transversality conditions

Removed `TauCeti.IsAcute` and `TauCeti.IsTransverse` from `AngleGeometry.lean`.
Compiled their correspondences before removal: the two projection-zero
conditions are exactly native `Submodule.IsAcute`, and one-sided
transversality is `Disjoint U Vᗮ`. These comparisons are RCLike-generic and
need no completeness or finite-dimensionality. All maintained paper and
comparator callers use the native predicate/property; pointwise proofs now
use native projection injectivity or disjointness explicitly.

Accepted [#16645](https://github.com/TauCetiProject/TauCeti/pull/16645),
`3b449bc8628f565cf81e0129f4bd235e041d9f08` (in pin `463ab293070d`), supplies
`Submodule.IsAcute`, `isAcute_iff_disjoint`,
`IsAcute.of_projectionGap_lt_one` and
`directedProjectionGap_lt_one_iff`. Its dimension-free gap-to-acuteness
replaces the old projection-zero/gap proofs; its finite directed-gap
characterization replaces the donor compactness/minimum-of-projection-norm
engine. Local acuteness symmetry is also retired. This records direct native
API consumption; no proof-adaptation lineage is inferred for #16645.

The literal source formulation of Definition 3.2,
`TauCeti.isAcute_iff_inf_orthogonal_eq_bot`, moves to the existing paper module
`DavisKahan/Geometry/Halmos/TwoProjections.lean`, proved directly by the native
predicate's disjointness characterization. The maintained source statement map
and full census now name `Submodule.IsAcute`; their old historical notes are
preserved. Generic infinite geometry no longer imports the old finite angle
donor just to obtain its predicate. The infinite-dimensional acute/gap-one
counterexample remains, along with the distinction between printed acuteness
and a uniform gap below one.

The trial-coordinate kernel characterization now takes native disjointness
and uses `Submodule.injOn_starProjection_iff_disjoint` with
`LinearMap.ker_eq_bot`. It retains the original omission of *both*
finite-dimensional hypotheses and does not require orthogonal projection onto
`range X`. The actual `tanThetaEmbedding = S |C|⁺`, its failure branch and
Ritz-residual identities are preserved; this predicate migration asserts no
operator equality with `Submodule.tanThetaMap`.

The finite converse/iff without a separate rank-equality parameter remains as
a short consequence of two native directed-gap characterizations. Section 8's
source dimension comparison uses Mathlib's disjoint-subspace rank bound and
orthogonal-complement dimension identity. The
infinite-dimensional approximate-annihilation lower-gap criterion remains:
it covers angles approaching `π/2` without attaining it, beyond the accepted
finite converse. Linear angle-operator presentations remain for the next slice.

Original donor source remains at
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/AngleGeometry.lean` and
`Residual/AngleEmbedding.lean`, Jon Crall / GPT 5.6 High, Kitware copyright,
Apache-2.0. The manifest preserves original declaration names and records
exactly which proof engine retires and which broader/source formulations remain.

Validation: focused finite, infinite, Ritz, counterexample, Section 8 and
changed audit builds passed. The full default `lake build` (21,535 jobs) and
`lake build Challenge` (19,783 jobs) passed without compiler or linter warnings.

## 2026-11-02: canonical Ky Fan sums throughout maintained consumers

Retired the finite-prefix definition `TauCeti.kyFanSum` and its
`kyFanSum_eq_sum_fin`, `kyFanSum_eq_sum_range`,
`kyFanSum_eq_linearMap_kyFanSum` and `kyFanSum_eq_kyFan` conversion aliases.
All maintained paper, donor, ideal and comparator statements now use
`LinearMap.kyFanSum A k`; the exact Fin/range correspondence is handled with
Mathlib's `Fin.sum_univ_eq_sum_range` where needed.

Accepted [#14136](https://github.com/TauCetiProject/TauCeti/pull/14136),
`d5e905c6f95e6e14eb5f36562be6cc5edb858995`, is integrated in the unchanged pin
`463ab293070d`. Its commit explicitly says no formalization was vendored or
adapted: this is independent work on the same roadmap result, not a DKPS proof
adaptation. Native `kyFanSum_min_finrank_range`/`kyFanSum_eq_nuclear`,
`kyFanSum_smul`, `norm_sum_inner_le_kyFanSum` and the Ky Fan seminorm application
law also replace `kyFanSum_eq_of_finrank_le`, `kyFanSum_real_smul` and
`sum_le_kyFanSum_of_orthonormal`. The pointwise-domination helper
`kyFanSum_le_of_singularValues_le` also retires; its paper caller sums the
pointwise comparison directly. Native monotonicity replaces the paper's
finite-index monotonicity proofs.

The donor retains four additional results: `eigenvalues_operatorAbs` is the
sorted-modulus eigenvalue identity; `sum_filter_lt_eq_sum_fin` still serves
finite-vector prefix consumers; `orthonormal_unimodular_smul` preserves an
arbitrary orthonormal family under independent unit phases; and
`sum_abs_le_kyFanSum_of_orthonormal` rephases coefficients to bound their
absolute **real parts**, used in the branch-free double-angle argument. The
native bound on the norm of a sum does not immediately give the sum of
absolute real parts; this rephasing proof remains on the native sum.

Original donor:
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/KyFan.lean`, originally
`ForMathlib.Analysis.InnerProductSpace.KyFan`, introduction `199390a`;
Jon Crall / Claude Fable 5, copyright Kitware, Inc., Apache-2.0.
Historical exploratory sources are not rewritten as current consumers.

Validation: focused donor/ideal/block-trace, branch-free double-angle, Ritz,
finite trace and source norm builds passed. Full default `lake build`
(21,535 jobs) and `lake build Challenge` (19,783 jobs) passed without compiler
or linter warnings.

## 2026-11-02: native product-map block sums and doubled spectra

Retired `UnitarilyInvariantSeminorm.orthogonalBlockSum` throughout maintained
Lean sources. The compiled carrier correspondence is exactly Mathlib's
`(A.prodMap B).withLpMap 2`, including the rectangular, scalar, subtraction
and product-unitary presentations. The local `orthogonalBlockSum_apply`,
`_smul`, `_sub`, `_comp`, `_adjoint` and `_linearIsometryEquiv` interfaces
retire; consumers use native product maps and explicit carrier changes.
No replacement local block-map definition or forwarding alias is introduced.

Accepted [#14456](https://github.com/TauCetiProject/TauCeti/pull/14456),
`13f061f3f1b1dfce3a28c5af2629c16b08b97584`, supplies
`LinearMap.adjoint_prodMap_withLpMap`,
`LinearMap.singularValues_prodMap_withLpMap_self` and
`LinearMap.kyFanSum_prodMap_withLpMap_self`. These replace the local adjoint
and doubled-block spectral/Ky Fan proofs, including arbitrary rectangular
RCLike maps and zero-dimensional spaces.

Accepted [#14451](https://github.com/TauCetiProject/TauCeti/pull/14451),
`9c78f15118d3d6dfa5db26ee032eeb0c7989686c`, supplies native unitary-orbit and
orbit-hull block stability and `UnitarilyInvariantSeminorm.map_prodMap_withLpMap_le`.
It replaces `orthogonalBlockSum_apply_le_of_kyFanSum_le`; its coupling theorem
requires neither finite dimension nor completeness. The unused local
`orthogonalBlockSum_mem_convexHull_twoSidedUnitaryOrbit` weighted-product
proof and its private real-scalar bridge retire. The
`singularValues_orthogonalBlockSum_congr` forwarding corollary also retires;
the scalar equality consumer applies native orbit stability and the accepted
orbit/singular-value equivalence directly.

Both integrations are in the unchanged pin `463ab293070d`; their integration
messages explicitly report no external formalization vendored. This records
independent implementations of the same roadmap results and transitive reuse
of accepted APIs, not DKPS proof-adaptation lineage.

Retained on the native map: the linear diagonal assembly,
symmetry/positivity and modulus compatibility, the block-subspace definition
and its projector formula, the scalar equality consequence used by finite
extremizers, and pointwise singular-value norm comparison. These additional
formulations are absent from the accepted module. The donor now imports only
the native block-sum module. The remaining trace assembly/instance consumers
explicitly import the still-local `Singular.Subspace` trace identity, rather
than obtaining it through unrelated block-map imports.

Historical source:
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/UnitarilyInvariantSeminorm/BlockSum.lean`;
split `7b732f4ca` under `RectangularUnitarilyInvariantNorm/BlockSum.lean`;
Jon Crall / Claude Fable 5, copyright Kitware, Inc., Apache-2.0. Original donor
names remain in the manifest even after their declarations are deleted.

The old real-convex-hull formulation was compiled directly from native
orbit-hull stability and `LinearMap.twoSidedUnitaryOrbitHull_eq_convexHull`
under the original restricted real scalar action, without finite dimension.
This verifies the scalar-action correspondence explicitly.

Validation: focused block, modulus/projector compatibility, source trace,
extremizer and doubled-Sylvester builds passed. Full default `lake build`
(21,535 jobs) and `lake build Challenge` (19,783 jobs) passed without compiler
or linter warnings. The obsolete local linter suppression was removed.

## 2026-11-02: native directed cross-projection maps

Retired `TauCeti.cosThetaMap`, `sinThetaMap` and `sinTwoAngleOperator` in
favor of `Submodule.cosThetaMap`, `Submodule.sinThetaMap` and
`Submodule.sinTwoAngleOperator`. Exact equalities of the old linear maps
with the native continuous maps' linear carriers were compiled before
removal over arbitrary RCLike inner-product spaces, without finite dimension
or completeness. The duplicate self-zero and defining double-angle
characterizations retire as well. Maintained finite matrix, singular-value
and UI-norm arguments use explicit `.toLinearMap`; norm and application
arguments use the native continuous maps directly. No global forwarding
map or adapter is introduced.

The accepted owners are [#14677](https://github.com/TauCetiProject/TauCeti/pull/14677),
`7fd5323416c03413b1fbc4c956b7bd7552b4d82c`, and
[#16645](https://github.com/TauCetiProject/TauCeti/pull/16645),
`3b449bc8628f565cf81e0129f4bd235e041d9f08`, in pin `463ab293070d`.
This is direct API consumption, with no inferred DKPS proof adaptation;
#14677 expressly reports no prior formalization followed.

The one-sided native double-angle map is `2 P_{Uᗮ} P_V P_U`.
The paper's separate ambient CFC `sin(2 Θ)` operator remains: this migration
does not identify those different operators. The trial-coordinate tangent
`S |C|⁺` and its Ritz-residual identities retain their scope. The ambient
projector Gram identity in `DoubleAngle/Gram.lean` remains on the native map;
the accepted rectangular isometry-block Gram identity does not directly
state that arbitrary-projector formula.

The duplicate operator-norm interval/Sylvester proof in
`SinTheta/Perturbation.lean` retires for the existing full UI-norm bound
specialized to native `UnitarilyInvariantSeminorm.opNorm`.
`RankOneSinTheta.lean` uses Mathlib's
`norm_sq_eq_add_norm_sq_starProjection` directly for the unit-vector
complement identity (pinned Mathlib `2cabef97b63d`,
`Analysis/InnerProductSpace/Projection/Basic.lean`). Its line operator-norm
formula now uses the native continuous map and omits the unused finite
ambient dimension assumption. Paper-facing theorem hypotheses are preserved.

Original directed-map donor:
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/AngleGeometry.lean`,
previous paper home `DavisKahan/FiniteDimensional/Core/AngleGeometry.lean`,
Jon Crall / GPT 5.6 High, Kitware copyright, Apache-2.0. Original names and
source anchors stay in the manifest. The finite positive angle-operator
presentations remain for the next canonical-modulus slice, together with
additional projector/basis results; they are not classified as unmatched
merely because their callers still use linear maps.

Validation: native-map correspondence, directed Gram, rank-one, Ritz,
principal-plane, counterexample, planar sharpness, trace and YWS focused
builds passed. Full default `lake build` (21,535 jobs) and
`lake build Challenge` (19,783 jobs) passed without compiler or linter warnings.


## 2026-11-02: native positive cosine and sine operators

Retired `TauCeti.cosAngleOperator`, `TauCeti.sinAngleOperator`,
`sinAngleOperator_eq_operatorAbs`, `singularValues_projection_sub_projection`
and `uiNorm_projection_sub_eq_sinAngleOperator` from `AngleGeometry.lean`.
The finite linear-map presentations agree with native
`Submodule.cosAngleOperator` and `Submodule.sinAngleOperator` after conversion
to continuous maps; both correspondences were compiled before deletion using
`LinearMap.toContinuousLinearMap_operatorAbs_eq_modulus`. Native completeness
requirements are discharged locally from the original finite-dimensional
hypotheses. Finite source-facing functional calculus uses the native sine
carrier; the mathematical statements of the direct-rotation and sharpness
results retain their scope.

The accepted owner is
`TauCeti.Analysis.InnerProductSpace.Projection.AngleOperator`:

- [#17050](https://github.com/TauCetiProject/TauCeti/pull/17050), integration
  `e36963f4148ed374ed24fcac1fe1953e93b69982`, provides the definitions,
  positivity, squares, commutation, symmetry and norm results. Its integration
  message explicitly says that no external formalization was vendored.
- [#19817](https://github.com/TauCetiProject/TauCeti/pull/19817), integration
  `140f78ce562fc8b1652cc184a409bf38a70cb81f`, provides
  `Submodule.singularValues_sinAngleOperator_eq_sub_starProjection`.
  The accepted provenance explicitly credits adaptation from Kitware DKPS
  `SinTheta/Perturbation.lean`, Jon Crall and GPT-6, Apache-2.0. This is
  proof descent, unlike the independent initial angle-operator implementation.

The finite UI-norm consumers apply native singular-value invariance directly,
without a retained donor forwarding lemma. The repeated projection-commutation
proof in finite direct rotation is replaced by the native theorem; square
identities likewise use `Submodule.sinAngleOperator_sq`.

Also retired the duplicate dimension-free bounded sine definitions in
`DavisKahan/Geometry/Angle/OperatorAngleGeneric.lean` and
`DavisKahan/InfiniteDimensional/SinTheta/General.lean`, after compiling their
full-scope correspondences. The generic sine symmetry, norm, positivity,
self-adjointness and contraction wrappers disappear in favor of native APIs.
Block sums, scalar transport and the additional spectral-angle consequences
remain. Fixed-field real/complex angle constructions await their own
correspondence migration. The source full-space cosine `sqrt(1-sin² Theta)`
and ambient CFC double-angle operator are distinct from the native directed
cosine and one-sided double-angle map and are preserved.

Historical finite source:
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/AngleGeometry.lean`, original
paper home `DavisKahan/FiniteDimensional/Core/AngleGeometry.lean`, Jon Crall /
GPT 5.6 High. Generic bounded source: `OperatorAngleGeneric.lean` at
`e4637c3919ae`, Jon Crall / Claude Opus 5, introduction `342438a66`.
The infinite-dimensional source at the same snapshot credits Jon Crall /
GPT 5.6 High; its promotion from the experimental surface is
`507ea63b55d8ae002256a4d9863415fb3e798361`. All three carry Kitware, Inc.
copyright and Apache-2.0 licensing. Earlier source-name evidence remains in
the manifest; deletion is not a claim that these authors wrote independent
upstream implementations.


## 2026-11-02: canonical finite majorization and convex descent

Retired the local `TauCeti.FiniteVector.prefixSum`, `WeaklyMajorized` and
`IsSymmetricConvex` definitions, prefix-sum algebra, weak-majorization basic
laws, coordinate-shrinking/solidness proofs and the local transfer-descent
engine. Maintained consumers use native `TauCeti.prefixSum`,
`IsWeaklyMajorizedBy` and `IsSymmetricConvex`, including source Section 8's
real/complex majorization and the Minkowski-sum gauge decomposition.
The equivalences of all three presentations were compiled first. In
particular, closure under transpositions gives closure under every
permutation by swap induction, so the predicate migration loses no scope.

Accepted owners:
[#14102](https://github.com/TauCetiProject/TauCeti/pull/14102), integration
`715fea57c28ebfd7287e23bcaf772e416a5f928f`, and
[#17175](https://github.com/TauCetiProject/TauCeti/pull/17175), integration
`1825b1a3978087c76c9c13f7c172e7433ca0376d`.
The former explicitly states independence from DKPS and bulk port #13865.
The latter moves prefix sums into
`TauCeti.Algebra.BigOperators.Finset.PartialSum` and generalizes their
additive/scalar API. This is consumption of independent accepted work,
not proof-adaptation attribution.

Also removed two copies of the finite-prefix/range-sum bridge:
`TauCeti.prefixSum_comp_val` in `SandwichMajorization.lean` and historical
`TauCeti.FiniteVector.prefixSum_comp_val` in `OperatorIdeal/Family/Schatten.lean`.
Both call `TauCeti.prefixSum_eq_sum_range` directly. The sandwich inequality
and the broader positive-exponent Schatten results remain.

The stronger MAJ-A14 result
`FiniteVector.exists_isTTransform_of_not_forall_le` remains: one swap average
preserves nonnegativity and prefix domination and strictly increases the
number of coordinates agreeing with the target. Native general descent
provides no such single-step certificate. The local `IsTTransform` records
one swap average; native `TauCeti.IsTTransform` allows a Robin Hood move
followed by an arbitrary permutation, so these relations are not identified.
The additional pointwise and total-sum consequences remain on the native
weak-majorization predicate. Finite gauge, zero-padding and rearrangement
presentations await subsequent canonical slices; they are not yet classified
as unmatched mathematics.

Historical source:
`e4637c3919ae:ForTauCeti/Analysis/Convex/Majorization.lean`, extraction
`6c958c237425ecacf403c670a15c5c65d01a59eb`, Jon Crall, GPT-5.6 Thinking,
Claude Fable 5 and Claude Opus 5. Original source homes remain in the manifest.
The two prefix/range helpers are recoverable at the same snapshot under
`ForTauCeti/Analysis/InnerProductSpace/SandwichMajorization.lean` and
`ForTauCeti/Analysis/OperatorIdeal/Family/Schatten.lean`, introductions
`8752c585f06b7c8548ec929ea41ec30f221af9f4` and
`90dceb24ddacda60c3839f316b0a0080631a64a2`; both credit Jon Crall and
Claude Opus 5. All carry Kitware, Inc. copyright and Apache-2.0 licensing.


## 2026-11-02: retire the finite-sequence symmetric-gauge bridge

Deleted `ForTauCeti/Analysis/Normed/SymmetricGauge.lean` (170 lines), including
`SymmetricGauge.ofFin`, `natPerm`, `toFiniteSymmetricGauge`, their embedding,
permutation and gauge proofs, finite majorization monotonicity and
`extend_eq_iSup_ofFin`. There are no maintained importers or declaration
consumers. No forwarding module or aliases remain.

Before deletion, compiled full correspondences identified `ofFin` with
`Finsupp.indicator (range n)` of the coordinate nnnorms and `natPerm` with
`Equiv.Perm.extendDomain Fin.equivSubtype`. The old finite gauge evaluations
agree with native `SymmetricGauge.finSeminorm`; its native symmetry proof and
`IsWeaklyMajorizedBy.apply_le` give the finite majorization law. The same
embedding equality derives the old nonnegative-real extension formula from
`extend_coe_eq_iSup_indicator`, without added antitonicity or finiteness.

Accepted integrations:
[#15917](https://github.com/TauCetiProject/TauCeti/pull/15917),
`6ff0822dc90cb2e050392623c4a504c93f52d7bd`, owns the sequence extension and
explicitly disclaims drawing on DKPS;
[#17212](https://github.com/TauCetiProject/TauCeti/pull/17212),
`5ac8d8e6560127be38a10a628fdeffeb7e871000`, adds `finSeminorm` and its symmetry
and majorization proofs by reusing the accepted finite descent. No direct
DKPS proof adaptation is claimed for that bridge.
[#18021](https://github.com/TauCetiProject/TauCeti/pull/18021),
`710e4228753cefbc3278e72292a7c21d6599a1dd`, moves the existing module unchanged
to `TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Basic`; it does not introduce
these declarations.

Historical source is `e4637c3919ae` under the deleted path, original module
introduction `18078bab944877bf757ae3cf2574f4c407bcc0cf`, finite bridge
`e79a0b5ecbb8dfb89c9327d9431dd37b3d599cee` and
`27a7623895865afe169d93e14d47f226cbd762e4`, extension-view checkpoint
`77721351e0de9fe3c3f7b37226be1412b19943ce`. The header credits Claude Opus 5,
Kitware, Inc. copyright, Apache-2.0. Earlier names and source evidence remain
in the existing extraction manifest.


## 2026-11-02: canonical diagonal matrices and any-basis SVD

Deleted `ForTauCeti/Analysis/InnerProductSpace/DiagonalOperator.lean` (191
lines): `TauCeti.diagOp`, its action/algebra/constant/adjoint helpers,
`singularValues_diagOp` and `exists_unitary_diagOp_factorization`.
All maintained users now take `Matrix.toLin b.toBasis b.toBasis
(Matrix.diagonal ...)` directly. No forwarding map or module remains.
The old rank-one sum equals this carrier for any `RCLike` orthonormal basis;
that full correspondence, including the absence of extra completeness or
finite-dimensionality hypotheses on the construction, was compiled first.

Accepted [#14214](https://github.com/TauCetiProject/TauCeti/pull/14214),
integration `03d87726208ff951996d950a44e5efda460d1513`, supplies
`Matrix.toLin_diagonal_apply_self`,
`Matrix.adjoint_comp_self_toLin_diagonal_apply`,
`Matrix.singularValues_toLin_diagonal` and
`LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp` in
`TauCeti.Analysis.InnerProductSpace.SingularValues`. The singular-value
result allows arbitrary finite index sets, complex coefficients and an
ordering permutation. The SVD works relative to any chosen orthonormal basis,
so it fully subsumes the local basis choice. Both old local conclusions were
compiled from these accepted results before deleting the donor proofs.
Pinned Mathlib's matrix-to-linear-map algebra, adjoint and scalar identities
replace the remaining helpers.

The generic square-gauge proof now calls native any-basis SVD directly. Its
`apply_adjoint` and `apply_operatorAbs` aliases are retired for native
singular-value invariance. The RoadmapBridge modulus check is preserved on
that native API. Planar pair-sequence, residual, sharpness, Ky Fan and
real/complex tangent-source statements retain their mathematical scope.
`NormCorrespondence` also drops its unused diagonal-permutation proof and
private coercion lemma; its source-facing absolute-diagonal and sorted
singular-value conclusions use native matrix results directly.

Historical donor source: `e4637c3919ae` under the deleted path, dependency-layer
extraction `bf84b6ff10c2adf06760b3ddc38c739e4687fb7f` from
`ForTauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm`. The header
credits Jon Crall and Claude Fable 5, Kitware, Inc., Apache-2.0. Refactoring
commit authorship is not original-proof attribution. The paper helper source
is `e4637c3919ae:DavisKahan/Sources/DavisKahan1970/Ideals/NormCorrespondence.lean`,
promotion `7500fcd559ce40bee8f68ff52a0f5a537f9ae8cc`, Jon Crall / OpenAI
GPT-5.6 Thinking, Kitware Apache-2.0. No direct DKPS proof adaptation is
claimed for #14214. The parallel finite symmetric-gauge packaging still
awaits canonical `Seminorm` consumption; it is not classified as unmatched.


### November 2: consume the native operator/gauge correspondence

Deleted the remaining 198-line
`ForTauCeti/Analysis/InnerProductSpace/UnitarilyInvariantSeminorm/Gauge.lean`.
Its `basisGauge`, `finiteSymmetricGauge`, homogeneity, triangle, permutation,
sign, shrinking, monotonicity and gauge-representation proofs are retired.
Accepted [#14662](https://github.com/TauCetiProject/TauCeti/pull/14662),
integration `38596bb4395faa26cd9c2ede1df65b5e67aeaa0b`, supplies
`UnitarilyInvariantSeminorm.gauge`, `gauge_apply`, `isSymmetricGauge_gauge`,
`map_eq_gauge_singularValues` and `ofIsSymmetricGauge`. Its scope is rectangular
maps over arbitrary `RCLike` fields, so the square complex paper interface is
covered without weakening its hypotheses. The PR explicitly states that no
external formalization was vendored: this is consumption of an independent
implementation, not a claim of DKPS proof adaptation.

The paper's `SymmetricNormingFunction.finiteGauge` now returns a native
`Seminorm`, with a compiled equality to its original chosen-basis diagonal
matrix evaluation. Reindexing handles `min (finrank E) (finrank E) = n`,
including dimension zero. Normalization, coherence, definiteness and all
original pointwise formulas are preserved. The reverse source construction
uses `ofIsSymmetricGauge`, retiring the separate singular-value triangle
proof. Native symmetric-gauge laws handle the base and sequence-norm
consumers. Necessary raw-matrix absolute-value and sorted-list correspondences
remain in the paper layer; its Ky Fan coherence proof has a private
chosen-basis/native-gauge bridge. The double-angle proof uses native
Gram/singular-value invariance directly.

Historical donor source is
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/UnitarilyInvariantSeminorm/Gauge.lean`,
extracted from the former aggregate module in
`bf84b6ff10c2adf06760b3ddc38c739e4687fb7f`. The header credits Jon Crall and
Claude Fable 5, Kitware, Inc., Apache-2.0. The source correspondence module's
original Jon Crall / OpenAI GPT-5.6 Thinking attribution is preserved. The
separate scalar `FiniteSymmetricGauge` bundle still has consumers and awaits
its own native migration; the temporary source sequence adapter packages
native seminorm values, without retaining the retired operator proof engine.


### November 2: native finite symmetric gauges, padding and transfers

Deleted the 153-line `FiniteSymmetricGauge` data/law/rearrangement engine from
`ForTauCeti/Analysis/Convex/Majorization.lean`. The paper's twenty generic
Section 8 gauge results now quantify over native `Seminorm ℝ (Fin n → ℝ)`
and `IsSymmetricGauge`. The old bundle and native pair were compiled to have
identical values in both directions; no definiteness or nonempty-index
assumption was added. Native `IsWeaklyMajorizedBy.apply_le`,
`IsSymmetricGauge.apply_le_of_prefixSum_le`, `map_comp_perm` and
`isSymmetricConvex_setOf_le` replace the local gauge proofs. The source
sequence decomposition likewise consumes native sublevel sets, deleting
`normingFiniteSymmetricGauge` and its temporary packaging adapter.

`Fin.revPerm` replaces the old `FiniteSymmetricGauge.revPerm` exactly.
`Tuple.sortDesc` replaces `antitoneSortPerm` after a compiled equality of
sorted values; the actual permutations may differ at ties. `Fin.append`
replaces `FiniteVector.zeroPadRight`, and native `prefixSum_append_zero`
and `IsWeaklyMajorizedBy.append_zero` retire the padding proof engine.
The source `zeroPad` statement remains, with a short correspondence to append.

`robinHood` and `prefixSum_robinHood` replace `FiniteVector.transfer` and
its action/prefix helpers at distinct coordinates. This qualification matters:
the old nested-update self-transfer added mass, while native self-transfer
is identity. Every productive step in the retained exact MAJ-A14 progress
proof has distinct endpoints. Its stronger single-swap-average relation
`FiniteVector.IsTTransform`, coefficient witness `isTTransform_robinHood`
and strict coordinate-agreement progress theorem remain; native
`TauCeti.IsTTransform` permits a further arbitrary permutation and is not
identified with this relation. The additional pointwise and total-sum
consequences remain on the native weak-majorization predicate.

Native symmetric gauges/padding/transfers are accepted in
[#14102](https://github.com/TauCetiProject/TauCeti/pull/14102), integration
`715fea57c28ebfd7287e23bcaf772e416a5f928f`, explicitly independent of DKPS
and bulk port #13865. Additional gauge symmetries come from
[#14662](https://github.com/TauCetiProject/TauCeti/pull/14662), integration
`38596bb4395faa26cd9c2ede1df65b5e67aeaa0b`.
Historical majorization source remains
`e4637c3919ae:ForTauCeti/Analysis/Convex/Majorization.lean`, extraction
`6c958c237425ecacf403c670a15c5c65d01a59eb`, Jon Crall / GPT-5.6 Thinking /
Claude Fable 5 / Claude Opus 5, Kitware, Inc., Apache-2.0.

The standard finite norm instances use native `PiLp` norms and
`Seminorm.isSymmetricGauge_piLp`, introduced by
[#16023](https://github.com/TauCetiProject/TauCeti/pull/16023), integration
`23602ef9b1bc4404e5e57bc41bbb8aed97d1c816`; that PR says nothing was
vendored and distinguishes the DKPS ideal-family port. The native sup norm
and `isSymmetricGauge_normSeminorm` replace the whole local `linftyGauge`
engine. The maintained Schatten truncation statement is unchanged, with a
proof through the native finite norm and triangle inequality. No direct
proof adaptation is claimed for these independent replacements.

`ForTauCeti/Analysis/Normed/FiniteLpGauge.lean` retains its all-real-exponent
power-sum formula and broader laws. At exponent zero it is constantly one,
whereas native `PiLp 0` counts support; negative exponents and the quasi-norm
range also prevent replacing the entire donor by the `p ≥ 1` API. Its
positive-exponent/native norm correspondence is compiled, including `0 < p < 1`.
The all-real padding statement is preserved as `lpGauge_append_zero`.
A short `norm_append_zero` identity remains on the canonical sup norm,
covering empty tuples; no corresponding named fact was found in the pinned
API. Source: `e4637c3919ae` under the retained path; original ForMathlib
introduction `a8d4ea3d05105135dc959a4e10f5ac5a50f2bede`, Jon Crall /
GPT-5.6 Thinking, Kitware, Inc., Apache-2.0.


### November 2: canonical invariant submodules and projection carriers

Retired `TauCeti.IsInvariant`, `projection`, `complementaryProjection` and
seven elementary symmetry/adjoint/complement/invariance/commutation wrappers
from `ForTauCeti/Analysis/InnerProductSpace/Spectral/Subspace.lean`.
Maintained consumers use `Module.End.invtSubmodule` membership and
`Submodule.starProjection.toLinearMap`. The full predicate/carrier
correspondences and commutation replacement were compiled without a finite
ambient-space assumption; finite adjoints retain their original hypotheses.
Native membership has an implicit vector argument, whereas the old predicate
made it explicit. Mathlib's
`mem_invtSubmodule_iff_forall_mem_of_mem` supplies that exact bridge at
restriction APIs. This changes elaboration, not mathematical scope.

The replacements are pinned Mathlib's invariant-submodule/projection API,
`starProjection_orthogonal`, `starProjection_isSymmetric`,
`IsSymmetric.adjoint_eq` and `orthogonalComplement_mem_invtSubmodule`;
Tau Ceti's `LinearMap.IsSymmetric.starProjection_apply_comm`, accepted in
[#16545](https://github.com/TauCetiProject/TauCeti/pull/16545), integration
`a2a2c9a9ba5c5d4e8a8dbb9ad641f17058b29206`; and
`Module.End.map_pointSpectralSubspace_le`, accepted in
[#14418](https://github.com/TauCetiProject/TauCeti/pull/14418), integration
`1f2ab68732510bdfccdd517505193dc128901c7d`. Both integration messages
state that no external formalization was vendored. This is independent
implementation consumption. Mathlib primitives at pin
`2cabef97b63d3275776b8b060d802de6a6fa1055` are pre-existing foundations,
not new DKPS upstream contributions.

Historical source:
`e4637c3919ae:ForTauCeti/Analysis/InnerProductSpace/Spectral/Subspace.lean`,
earlier `DavisKahan/FiniteDimensional/Core/SpectralSubspace.lean`, Wave-1
extraction `1fbd3918f`, dependency-closure promotion `88c574dc5`. The
header credits Jon Crall / GPT 5.6 High, Kitware, Inc., Apache-2.0. Original
`Reduces`/`SpectrumIn` declaration names remain in the manifest as source
history. Four unused private elementary composition proofs are also removed
from `DavisKahan/FiniteDimensional/DirectRotation/Basic.lean`; that module's
Jon Crall / GPT 5.6 High / OpenAI GPT-5.6 Thinking header is preserved.
Source intertwiner and rotation formulas remain unchanged on native carriers.

The donor retains its arbitrary-linear-map restriction/ambient
restricted-point-spectrum correspondences, its finite-dimensional real
spectrum/continuous-carrier bridge without a symmetry assumption, and the
point-spectrum-to-form-bound consequences. No exact accepted replacement for
those full statements is identified in this slice. Coordinate tangent and
arbitrary-eigenframe consumers keep their stronger mathematical scope.

The competitor-pinch positivity proof in the paper's direct-rotation
majorization theorem now uses Mathlib `LinearMap.IsPositive.adjoint_conj`
and `add`, retiring the manual symmetry and quadratic-form calculation.
Finite coordinate counterexamples retain their original formulas, with
coordinate lemmas stated on native continuous projection evaluations.
The unrelated `BoundedSpectralSelection.projection` record field is unchanged.

The YWS example theorems `pointInternalGap_middleSharpness`,
`pointInternalGap_orthogonalSharpness` and `pointInternalGap_section1` now
consume Mathlib `Module.End.eigenspace_mem_invtSubmodule` for their
invariant-eigenspace premise. This is foundation reuse; the complete
sharpness/gap examples remain DKPS/YWS mathematics. Their original per-file
Kitware/Apache-2.0 authorship headers and source at `e4637c3919ae` under
`YuWangSamworth2015/YuWangSamworth2015/Symmetric/` remain intact.


## 2026-11-02: native singular-value extrema, energy and right-vector gap

The installed pin `463ab293070d4cb355d0a0e036469464070088bc` contains
[#19338](https://github.com/TauCetiProject/TauCeti/pull/19338), integration
`1e77c6499fb5e9f35cb57611638b25c3de9ce0b6`. Its accepted message and source
explicitly adapt `ForTauCeti/Analysis/InnerProductSpace/Singular/Subspace.lean`
and `YuWangSamworth2015/YuWangSamworth2015/Core/SingularSubspace.lean`.
This supersedes the historical October 21 “Open” snapshot above. The native
`LinearMap.norm_adjoint_comp_self_sub_adjoint_comp_self_apply_le` replaces
`TauCeti.norm_gram_sub_gram_apply_le`, including trivial spaces; growth constants
need no additional sign assumptions. The paper-facing
`sq_gap_mul_sum_cross_singularVectors_le` now applies native
`sq_mul_sum_sum_norm_inner_rightSingularBasis_sq_le_four_mul_card_mul_sq`
through explicit squared-Gram-eigenvalue and canonical-right-basis equalities.
Its statement and original hypotheses remain. This is the canonical Gram
basis theorem, not a replacement for arbitrary-eigenframe YWS theorems.

The same slice retires the contraction bound, four extremal gain/attainment
proofs, squared-energy/basis-invariance proofs and square Gram-adjoint spectrum
proof from the Singular/Subspace donor. Consumers apply native
`singularValues_le_of_norm_apply_le`, `singularValues_mul_norm_le_norm_apply`,
`norm_apply_le_singularValues_mul_norm`, `norm_apply_rightSingularBasis`,
`trace_adjoint_comp_self_eq_sum_norm_apply_sq`,
`trace_adjoint_comp_self_eq_sum_sq_singularValues`,
`sum_norm_apply_sq_eq_sum_norm_apply_sq`, and
`eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint`.
Explicit Fin/Finsupp, real-scalar and span-index bridges preserve the full
original rectangular RCLike scope. Finite-source/infinite-target contraction
callers use the finite range restriction, with no new completeness assumption.

Accepted source anchors for these APIs are
[#14677](https://github.com/TauCetiProject/TauCeti/pull/14677)
`7fd5323416c03413b1fbc4c956b7bd7552b4d82c`,
[#14820](https://github.com/TauCetiProject/TauCeti/pull/14820)
`561df1ec2196f312ef0c607bdfe3e202535374c1`,
[#14442](https://github.com/TauCetiProject/TauCeti/pull/14442)
`09e43a78d09cdef107d8604de0517331119edd6e`, and
[#13839](https://github.com/TauCetiProject/TauCeti/pull/13839)
`0229509ce8dcd20951f52978eb5e6b20f595ea47`.
These native implementations and transitive dependencies are distinct from the
explicit #19338 adaptation; shared mathematical statements imply no proof descent.
#14820 explicitly reports no external formalization vendored. Its
`LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero` also replaces
`TauCeti.opNorm_eq_singularValues_zero` from TwoDimensionalSingularValues,
including every paper and sharpness caller; the native theorem covers dimension
zero too. The planar Gram trace wrapper remains and uses native energy identities.

Historical source is recoverable at `e4637c3919ae` under the donor paths above:
Singular/Subspace, introduced at `29506b0`, Jon Crall / Claude Opus 4.8;
TwoDimensionalSingularValues, introduced at `cd7541b`, Jon Crall / GPT-5.6
Thinking; YWS Core/SingularSubspace, Jon Crall / GPT-5.6 High. All retain
Kitware copyright and Apache-2.0 lineage. The extraction manifest preserves
original retired declaration names.

Retained Singular/Subspace results have specific additional content:
dimension/completeness-free symmetry of unitary conjugation; sorted signed
spectra of arbitrary symmetric maps rather than positive Gram operators;
Gram conjugation at the selected `choosePolarUnitary` witness; modulus trace in
an arbitrary basis; and its energy and explicit squared-growth consequences.
Their proofs consume native engines where available. Native finite-dimensional
adjoint conjugation or an existential polar witness does not replace those full
statements. Planar pair-sequence/determinant reductions and arbitrary-eigenframe
paper theorems also remain.


## 2026-11-02: consume the native approximation-number data representation

Retire `ContinuousLinearMap.approximationNumber`,
`TauCeti.ApproximationNumber.approximationSingularValue`,
`ContinuousLinearMap.kyFanGaugeReal` and the obsolete
`approximationNumber_eq_singularValue_toReal` conversion lemma. Maintained
ForTauCeti, paper-facing and Challenge consumers now use
`(T.singularValue n : ℝ)` and `(T.kyFanGauge k : ℝ)` directly. Partially
applied real sequences use explicit coercion functions. No replacement aliases,
notation, completeness requirements or nonnegative-real-threshold restrictions
are introduced. Original signed real formulas remain signed real formulas.
Redundant unfolding, coercion and positivity steps are removed where the native
representation makes Lean discharge them directly.

The native construction and elementary calculus are accepted in independent
[#14501](https://github.com/TauCetiProject/TauCeti/pull/14501), integration
`0095123bf736b0ed2b5df5986ee34f1b6640f0ea`, present in pin
`463ab293070d4cb355d0a0e036469464070088bc`. That integration explicitly says
it does not vendor or follow DKPS bulk port #13866. Shared roadmap targets do
not make this a Kitware proof port. The original DKPS Basic source was adapted
from Mathlib PR #32126; preserve that ancestry separately.

Source anchors are `e4637c3919ae:ForTauCeti/Analysis/OperatorIdeal/ApproximationNumber/`
`Basic.lean`, `Core.lean` and `CanonicalGauge.lean`; the earlier Basic source is
`fc38eb48b9b49f2e1d87fe0c7022dc5e262820a7:ForMathlib/Analysis/Normed/Operator/ApproximationNumber.lean`.
Basic authors: Jon Crall, OpenAI GPT-5.6 Thinking, Niels Voss, Arnav Mehta,
Rawad Kansoh; Core: Jon Crall / OpenAI GPT-5.6 Thinking; CanonicalGauge:
Jon Crall / GPT-6. All carry Kitware copyright and Apache-2.0 licensing.
This checkpoint retires the data aliases, not every law in their old modules:
shared scalar law wrappers and the separate `kyFanApproximationGauge` sum
remain intermediate consumption work. They are not classified as unmatched.
The genuine incomplete-target comparison/subspace transport, localization,
strong-cutoff and broader positive-exponent mathematics is preserved.

The same checkpoint deletes `ContinuousLinearMap.approximationNumber_nonneg`
and `TauCeti.ApproximationNumber.approximationSingularValue_nonneg`. Their
maintained callers use `NNReal.coe_nonneg` on native singular values directly;
this order fact in pinned Mathlib `2cabef97b63d3275776b8b060d802de6a6fa1055`
needs none of the extra Hilbert-space hypotheses
of the old second wrapper. Original arbitrary-field and incomplete-space uses
are preserved. Other shared scalar laws remain a subsequent consumption slice.


## 2026-11-02: native approximation-number calculus and universe-safe rank bounds

The basic approximation-number donor now retains only
`ContinuousLinearMap.singularValue_comp_eq_of_leftInverse`. Retire its nineteen
shared scalar calculus wrappers and the obsolete infimum-index instance. All
production consumers use the accepted native calculus, with explicit real
coercions at paper-facing formulas:

| Retired local formulation | Accepted native declarations / bridge |
| --- | --- |
| `approximationNumber_eq_iInf`, `le_approximationNumber_iff` | `singularValue_def`, `le_singularValue_iff`; `NNReal.coe_iInf`, `Real.toNNReal_le_iff_le_coe` |
| `approximationNumber_eq_norm_sub_of_forall_le` | `singularValue_eq_nnnorm_sub` |
| `approximationNumber_index_zero`, `approximationNumber_zero` | `singularValue_zero`, `zero_singularValue`; `coe_nnnorm` |
| `approximationNumber_antitone`, `approximationNumber_le_norm` | `antitone_singularValue`, `singularValue_le_nnnorm`; `NNReal.coe_mono`, `coe_le_coe` |
| `approximationNumber_le_norm_sub`, both rank cutoffs | `singularValue_le_nnnorm_sub`, `singularValue_eq_zero_of_rank_le` |
| `exists_rank_le_norm_sub_lt_approximationNumber_add` | `exists_rank_le_nnnorm_sub_lt` at a typed nonnegative threshold |
| `approximationNumber_add_le_add_norm`, `approximationNumber_add_le` | `singularValue_add_le`, `singularValue_add_index_le` |
| `abs_approximationNumber_sub_approximationNumber_le` | `abs_singularValue_sub_singularValue_le` (already real-valued) |
| `approximationNumber_comp_add_le_mul`, the two one-sided bounds, `approximationNumber_comp_comp_le` | `singularValue_comp_add_le_mul`, `singularValue_comp_le_right`, `singularValue_comp_le_left`, `singularValue_comp_comp_le` |
| `approximationNumber_smul` | `singularValue_smul`; `congrArg NNReal.toReal` |

These native APIs are accepted in independent
[#14501](https://github.com/TauCetiProject/TauCeti/pull/14501), integration
`0095123bf736b0ed2b5df5986ee34f1b6640f0ea`, present in pin
`463ab293070d4cb355d0a0e036469464070088bc`. Its disclosure explicitly says it
does not follow or vendor DKPS bulk port #13866. Preserve the separate original
DKPS adaptation from Mathlib PR #32126. Precise pre-retirement scalar statements
are recoverable at `7635423d9:ForTauCeti/Analysis/OperatorIdeal/ApproximationNumber/Basic.lean`;
original source is `e4637c3919ae` at that path, earlier
`fc38eb48b9b49f2e1d87fe0c7022dc5e262820a7:ForMathlib/Analysis/Normed/Operator/ApproximationNumber.lean`.
Original authors: Jon Crall, OpenAI GPT-5.6 Thinking, Niels Voss, Arnav Mehta,
Rawad Kansoh; Kitware copyright, Apache-2.0.

The real lower-bound characterization was compiled against the native API
for **arbitrary real thresholds**, including negative ones, over independent
source/target universes and arbitrary nontrivially normed fields and seminormed
spaces. No positivity restriction was introduced. The unused best-approximant,
characteristic and extra rank-cutoff wrappers retire rather than remaining as
aliases. The block-sum near-minimizer proof now calls native existence directly;
its positive error is represented by `⟨ε, hε.le⟩`, so its real value is exactly ε.
Scalar transport and real complexification use the native defining infimum.

The retained contractive-left-inverse theorem has the original arbitrary-field,
seminormed-space and independent-universe scope and does **not** require the
embedding to be surjective. Accepted isometry-equivalence invariance does not
cover that full statement. Its carrier is now native `singularValue`; the one
real-valued gauge consumer uses `congrArg NNReal.toReal`. Only that genuine
consumer imports the donor Basic module; former shared-calculus users import
accepted Basic directly. Core/KyFan wrappers and the separate sum alias remain
the next consumption work, not a claim of unmatched mathematics.

Also delete `ForTauCeti/SetTheory/Cardinal/Lift.lean` and
`ForTauCeti/LinearAlgebra/Dimension/RankComp.lean`. Pinned Mathlib
`2cabef97b63d3275776b8b060d802de6a6fa1055` provides the exact
`Cardinal.lift_le_nat_iff`, the stronger lifted
`LinearMap.lift_rank_comp_le_right`, and `LinearMap.rank_comp_le_left`.
Consumers use those directly, with `toLinearMap` and native lift cancellation.
Full old cardinal and all three rank-helper signatures compiled over independent
universes, arbitrary semirings/modules and topological spaces, preserving their
scope beyond the normed-field approximation-number specialization. This is reuse
of pre-existing Mathlib facts; no DKPS proof descent or unverified introduction
PR is claimed.

Original donor paths are recoverable at `e4637c3919ae` and `7635423d9`;
rank-plumbing extraction anchor
`8874c1789ce9a2cd0742c9974b1ede44bc5b66de` records their earlier approximation-number
ancestry. Both original headers credit Jon Crall, OpenAI GPT-5.6 Thinking,
Niels Voss, Arnav Mehta, Rawad Kansoh and Claude Opus 5, Kitware copyright,
Apache-2.0. Preserve original source names (including pre-extraction names) in
the manifest; remove only active module-plan and extraction-cluster entries.


## 2026-11-02: canonical infinite diagonals and accepted gauge faithfulness

Retire the local `diagCoord`, `diagOpLp`, `truncDiagOpLp` construction and
its norm, truncation/rank/tail, compactness, convergence, singular-value formula
and finite-support proof engine. Halmos angle operators now use `lp.diagonalCLM`;
compactness does not require sorted coefficients. Native
`lp.exists_singularValue_diagonalCLM_eq` supplies the sequence-space witness in
PrescribedSequence. The original arbitrary infinite-dimensional Hilbert-space
realization, including nonseparable spaces, remains: it needs the countable closed
span, Hilbert-basis conjugation and zero extension. The extension theorem retains
its incomplete-ambient scope with only `W.HasOrthogonalProjection`. The generic
contractions helper is deleted, and unitary conjugation uses native invariance.

The accepted diagonal engine is [#15706](https://github.com/TauCetiProject/TauCeti/pull/15706),
integration `bab29bb854c90d9b9565ccf87c28b09841e78154`, in pin
`463ab293070d4cb355d0a0e036469464070088bc`. Its general lp constructor was later
moved by #21091 (`2ca1127e251c2849880bc31d0478e87692dd2953`); that move is not
the constructor's introduction. No explicit DKPS adaptation or independence
disclosure was found for #15706, so no proof-descent claim is made. Its use of
Mathlib `lp.mapCLM` is transitive reuse. The unsorted convergence theorem is
covered by native compactness plus `IsCompactOperator.tendsto_singularValue`,
independent #14589 (`c83058a3d5ab008a376e25d7330650b5bcec8179`). The original
operator and truncation correspondences and unsorted convergence compiled with
the original arbitrary scalar universes. Only star-fixed-coefficient
self-adjointness remains in DiagonalSequence, as `lp.isSelfAdjoint_diagonalCLM`;
the coordinate inner-product proof is adapted to the native carrier.

Delete the ExtendedSequence bounded/unbounded diagonal proof engine in favor of
`SymmetricGauge.extend_eq_of_operatorIdealFamily_eq`, accepted in
[#20867](https://github.com/TauCetiProject/TauCeti/pull/20867), integration
`cbc46d8963d5c26811ed734b54ff066735dc77bf`. This explicitly adapts the Kitware
Family/SymmetricGauge donor (accepted header Claude Opus 5 / GPT-6, Apache-2.0).
The original local theorem permits arbitrary scalar universe and independently
fixed carrier universes; the accepted theorem is stated at universe zero. A
small scalar-isomorphism and ULift reduction transports arbitrary complete
Hilbert-space operators to those fixed universes and derives native family
equality. This preserves the full theorem while consuming the accepted engine.
Its isometry invariance is explicitly DKPS-adapted #13866
(`7bbe813acf610ee6db4caba078b9c4facf357b90`), distinct from the unestablished
proof ancestry of #15706. The downstream `approxSeq` correspondence stays.

Historical sources are recoverable at `e4637c3919ae` and pre-retirement
`0285eb77b` under `ForTauCeti/Analysis/OperatorIdeal/ApproximationNumber/`:
DiagonalSequence (introduction `b24cd4145659ca6cc8784c53ec0fea30a09ae328`,
Jon Crall / Claude Opus 5, variant `claude-opus-5[1m]`), PrescribedSequence
(introduction `036581df09d39cc706306126ccb41c9edce2bf9c`, Jon Crall / Claude
Fable 5), and ExtendedSequence (Jon Crall / Claude Opus 5). All retain Kitware
copyright and Apache-2.0 licensing. Original declaration names remain in the
manifest; the unbounded diagonal multiplication donor is unchanged except for
its reference to the canonical bounded companion.


## 2026-11-02: remove the CanonicalGauge real-coercion facade

Delete `ForTauCeti/Analysis/OperatorIdeal/ApproximationNumber/CanonicalGauge.lean`.
Its remaining four forwarding laws are read directly from accepted APIs:
`kyFanGauge_one` with `coe_nnnorm`, `kyFanGauge_def` with `NNReal.coe_sum`,
pointwise `SameSingularValues` equality with `congrArg NNReal.toReal`, and
`SameSingularValues.kyFanGauge_eq` under the same coercion. All maintained
paper and donor consumers migrate directly; no replacement facade is introduced.
The original arbitrary-field, seminormed-space and independent-universe scope
is retained, including incomplete-target subspace transport.

The elementary native gauges are independent #14501
(`0095123bf736b0ed2b5df5986ee34f1b6640f0ea`); relation and gauge invariance are
explicitly DKPS-adapted [#13866](https://github.com/TauCetiProject/TauCeti/pull/13866),
integration `7bbe813acf610ee6db4caba078b9c4facf357b90`. Both are in accepted pin
`463ab293070d4cb355d0a0e036469464070088bc`. Original CanonicalGauge source is
recoverable at `e4637c3919ae` and pre-retirement `73633756b` under the path above;
Jon Crall / GPT-6, Kitware copyright, Apache-2.0. The original data alias was
retired in the earlier canonical-data checkpoint; this completes retirement of
its forwarding module. Other genuine localization and subspace mathematics
remains in its owning modules.


## 2026-11-02: remove Core's shared singular-value calculus

Retire all ten `approximationSingularValue_{zero_map,zero,smul,neg,antitone,
le_opNorm,add_le,adjoint,comp_le,eq_singularValues}` wrappers from
`ForTauCeti/Analysis/OperatorIdeal/ApproximationNumber/Core.lean`, including
their downstream exports. Consumers apply native zero, norm, scalar,
antitonicity, perturbation, adjoint, ideal and finite-identification laws,
with explicit real coercion congruences/order bridges. Negation uses native
homogeneity at `-1`. No source-facing formula or completeness/universe scope
is narrowed.

Native elementary calculus is independent #14501
(`0095123bf736b0ed2b5df5986ee34f1b6640f0ea`); finite identification is independent
[#14820](https://github.com/TauCetiProject/TauCeti/pull/14820)
(`561df1ec2196f312ef0c607bdfe3e202535374c1`). Adjoint invariance is accepted in
[#14759](https://github.com/TauCetiProject/TauCeti/pull/14759), integration
`2fb91e15df5a29a0a51617e038afcfd6736a0d8f`; neither its source nor integration
discloses adaptation or independence, so no proof-descent claim is inferred.
All are present in pin `463ab293070d4cb355d0a0e036469464070088bc`.

Historical Core source is recoverable at `e4637c3919ae` and pre-retirement
`bcd58fb6e` under the path above, with earlier
`DavisKahan/OperatorIdeal/ApproximationNumbers/Core.lean` ancestry: Jon Crall /
OpenAI GPT-5.6 Thinking, Kitware copyright, Apache-2.0. Genuine SOT cutoff and
localization results, the incomplete-space projection predicate and approximate
orthonormal variational theorem remain. The scalar Ky Fan wrappers and separate
gauge alias are still pending consumption, not classified as unmatched.


## 2026-11-02: retire the final Ky Fan data alias

Delete `TauCeti.ApproximationNumber.kyFanApproximationGauge` and its definitional
conversion theorem `kyFanApproximationGauge_eq_kyFanGauge`, including downstream
exports. All maintained paper and donor expressions use `(T.kyFanGauge k : ℝ)`
directly. This covers the unbounded Sylvester class, Riccati bounds, finite and
infinite tangent representatives, SOT cutoffs/localization and scalar/ideal
transport. Remove the obsolete unfolding and conversion proof steps. The
original real formulas, signed coefficients, hypotheses and carrier/scalar
universes are unchanged; no replacement alias or notation is introduced.

The native gauge is accepted in independent
[#14501](https://github.com/TauCetiProject/TauCeti/pull/14501), integration
`0095123bf736b0ed2b5df5986ee34f1b6640f0ea`, present in pin
`463ab293070d4cb355d0a0e036469464070088bc`. Its real coercion is definitionally
the retired value; this is canonical representation reuse, not inferred DKPS
proof adaptation. Original source is recoverable at `e4637c3919ae` and
pre-retirement `3b796085a` under
`ForTauCeti/Analysis/OperatorIdeal/ApproximationNumber/Core.lean`, with earlier
`DavisKahan/OperatorIdeal/ApproximationNumbers/Core.lean` ancestry: Jon Crall /
OpenAI GPT-5.6 Thinking, Kitware copyright, Apache-2.0. Original declaration names
remain in the existing manifest. Genuine SOT/localization and incomplete-space
results remain; scalar gauge-law wrappers are still pending consumption.

## 2026-11-02: consume the remaining shared gauge, projection and polar APIs

The retained-donor comparison uses Tau Ceti
`463ab293070d4cb355d0a0e036469464070088bc`, Mathlib
`2cabef97b63d3275776b8b060d802de6a6fa1055` and Lean `v4.36.0-rc1`.
The pre-retirement local mathematics is recoverable at `3b0cfebc5`.
This is consumption of accepted results, with no new submission or PR repair.

**Ky Fan laws.** Retire the shared real-valued laws in approximation-number
`Core` and `KyFan`, their paper-library exports, and the scalar-generic addition
wrapper. Consumers use native zero/one, homogeneity, ideal/norm bounds, adjoint
invariance, finite singular-value identification and triangle inequality, with
explicit `NNReal` coercions. Negation follows homogeneity at `-1`. Retire the
unused real continuity wrapper; native `continuous_kyFanGauge` already supplies
continuity. Remove Core forwarding declarations to genuine restriction,
projection and split-embedding donor facts without labeling those facts accepted.

The native elementary laws are independent
[#14501](https://github.com/TauCetiProject/TauCeti/pull/14501), integration
`0095123bf736b0ed2b5df5986ee34f1b6640f0ea`. Native adjoint invariance is
[#14759](https://github.com/TauCetiProject/TauCeti/pull/14759), integration
`2fb91e15df5a29a0a51617e038afcfd6736a0d8f`; no explicit proof-adaptation or
independence disclosure was found. Finite gauge identification and pair-local
triangle inequality are
[#15423](https://github.com/TauCetiProject/TauCeti/pull/15423), integration
`abc7ac35a2fa3a5e87ddcac3b6e3209aa7e6cd6d`, using the finite singular-value
calculus of independent #14820. Complete-source triangle inequality is
[#16133](https://github.com/TauCetiProject/TauCeti/pull/16133), integration
`350fb9e6dedfc46255d67193b19739817600ad3a`. Neither triangle integration makes
an explicit DKPS proof-descent disclosure; overlap alone establishes none.

The native triangle theorem needs completeness of the source only, so it
replaces the finite-source compression proof even with an incomplete target.
Keep `kyFanGaugeReal_add_le_of_exists_finiteRestriction`: its hypothesis concerns
finite restrictions of `S + T` alone and assumes neither ambient space complete;
the native global `HasMinMaxLowerBound` capability is stronger. Keep contractive
split-embedding invariance without surjectivity, incomplete-space projection
facts, SOT cutoff/localization, the approximate orthonormal variational theorem
and Bochner integration. Existing completeness binders on retained consumer
results are made explicit when stronger upstream proofs render them incidental.
Historical sources are `e4637c3919ae` under
`ForTauCeti/Analysis/OperatorIdeal/ApproximationNumber/{Core,KyFan}.lean` and the
earlier `DavisKahan/OperatorIdeal/ApproximationNumbers/Core.lean`; authors Jon
Crall, OpenAI GPT-5.6 Thinking and Claude Opus 5, Kitware copyright, Apache-2.0.
Original names remain in the extraction manifest.

**Projection geometry.** Retire local Pythagoras and finite-family
projection/Parseval engines, the complementary-basis Parseval wrapper and
`Spectral.ResidualGap.norm_sq_starProjection_of_span_range`. Callers apply
Mathlib's `Submodule.norm_sq_eq_add_norm_sq_starProjection` and
`starProjection_orthogonal_val`, and native
`Orthonormal.starProjection_apply_eq_sum` / `norm_starProjection_sq_eq_sum`.
A finite subset of an arbitrary family is restricted to its subtype; the
finite sum is transported with `Finset.sum_coe_sort`. This preserves the original
incomplete-ambient scope. Complementary Parseval uses native
`OrthonormalBasis.norm_starProjection_orthogonal_spanIndices_sq`, rewriting the
public `spanIndices_eq_span` equation.

Family formulas come from independent
[#16089](https://github.com/TauCetiProject/TauCeti/pull/16089), integration
`f1031b9e4fc722623197777fbb84d58909c46d35`, whose integration explicitly says
nothing was taken from DKPS #13864. Complementary selected-span Parseval comes
from [#20342](https://github.com/TauCetiProject/TauCeti/pull/20342), integration
`93100a5ab2aab79794c6da85a98e8747aaa29591`, which explicitly reports DKPS YWS adaptation and builds on the
accepted BasisSpan and independent family APIs. Keep those distinct lineages.
The arbitrary-two-basis projector-distance identity
`sum_norm_sub_starProjection_span_sq_eq` and its block-counting proof remain;
#16089 explicitly distinguishes that result from its family sine formula.
Historical Geometry introduction `f44d966`, authors Jon Crall, Claude Fable 5,
Claude Opus 4.8; ResidualGap introduction
`519e08272205896c588aee4a6de90861bc897f01`, authors Jon Crall, Claude Opus 5;
Kitware copyright, Apache-2.0. Original declarations and retained ownership are
recorded in the existing manifest.

**Polar factories.** Retire `polarUnitaryEquiv`, `coe_polarUnitaryEquiv`,
`polar_decomposition_of_isUnit` and the unused
`exists_polar_decomposition_unitary`. The finite direct rotation consumes
`(A.polarIsometry hinj).toLinearIsometryEquiv rfl` directly. Its characteristic
linear-map equation uses the public `polarIsometry_toLinearMap` theorem;
module transparency does not justify unfolding the native factory.
Native injective polar factorization is
[#16080](https://github.com/TauCetiProject/TauCeti/pull/16080), integration
`18681919170b67de8799d152b7a29a9a6a315889`; the integration cites existing APIs
and mathematical references but does not explicitly disclose DKPS adaptation or
independence. The existential square factorization is native
`exists_linearIsometryEquiv_comp_operatorAbs_eq rfl` with equality reversed,
including zero-dimensional spaces. It comes from independent
[#16127](https://github.com/TauCetiProject/TauCeti/pull/16127), integration
`2b69ec4d366e7d65e006370c54e65109a08a02b9`, which explicitly disclaims copying
or adapting DKPS. Original local source `e4637c3919ae`, introduction `3676b55`,
Jon Crall / Claude Opus 4.8, Kitware copyright, Apache-2.0.

Keep `choosePolarUnitary` and both identities at its selected witness: the
singular kernel completion is a choice, whereas canonical `polarFactor` vanishes
on the kernel. The rectangular sign-invariance and normal-adjoint modulus
extras have no exact pinned replacement; native `operatorAbs_adjoint` is a
conjugation identity with different content. Broader prescribed-sequence
realizations, incomplete-target transport/localization, and the arbitrary-frame
results remain donor mathematics. Retention is based on actual hypotheses and
conclusions, not an inference that an overlapping roadmap node was integrated.

The final comparison also retires the Bochner module's
`norm_le_one_of_mem_unitary`, `kyFanGaugeReal_comp_comp_le_of_norm_le_one` and
`kyFanGaugeReal_unitary_comp_comp`: the Fourier-orbit consumer directly applies
`kyFanGauge_comp_linearIsometryEquiv` after Mathlib's
`Unitary.linearIsometryEquiv` conversion. This preserves arbitrary Hilbert-space
dimensions, separate carrier universes and the zero space. The accepted
Isometry API explicitly credits DKPS adaptation in
[#13866](https://github.com/TauCetiProject/TauCeti/pull/13866), integration
`7bbe813acf610ee6db4caba078b9c4facf357b90`; distinguish that descent from the
independent elementary gauge laws. This consumes a different DKPS-adapted
foundation; it does not establish that the Bochner unitary proof was ported.
The original Bochner source was the
`DavisKahan/Experimental/MathAhead/HiddenFoundations/KyFanBochner.lean` sketch,
restated and reproved by Jon Crall / OpenAI GPT-5.6 Thinking under Kitware's
Apache-2.0 license; its maintained pre-retirement home is the `ForTauCeti`
KyFanBochner module at `3b0cfebc5`, whose maintained header also credits
Claude Opus 5. Its integral inequality and private
seminorm/Hahn--Banach proof remain, with no full pinned replacement found.

The YWS statistics module's one-use
`sinThetaSq_eq_sum_sq_norm_starProjection_orthogonal` helper is also retired for
native `TauCeti.sinThetaSq_eq_sum_norm_starProjection_orthogonal_sq` from
independent #16089. The source-facing Frobenius-sine wrapper and arbitrary-frame
residual estimates remain in their established paper home. This replacement
consumes the family formula for the same input family; it does not substitute a
canonical perturbed eigenbasis for the arbitrary eigenframes of the paper.

The retired YWS helper is from `3b0cfebc5:YuWangSamworth2015/`
`YuWangSamworth2015/Core/Statistics.lean`; its header credits Jon Crall and
GPT 5.6 High, Kitware copyright, Apache-2.0.

Validation at the completed local consumption checkpoint: the affected-module
build, full default `lake --wfail build`, and `lake --wfail build Challenge`
all passed without warnings, using `LEAN_NUM_THREADS=8` and CPU affinity `0-7`.
The final logs are `/tmp/dkps-migration-consumers8.log`,
`/tmp/dkps-migration-full.log`, and `/tmp/dkps-migration-challenge.log`.
The import-layer check reports no violations. The static declaration-name scan
still reports 38 unrelated external-name, older migration-map and audit-metadata
findings; it is not reported green. This slice updates the two stale S1
split-embedding registrations to their surviving canonical declarations.
No paper-result boundary or semantic completion status is changed.

### Submission author metadata correction — 2026-11-02

The four prepared PR commits now name `joncrall <erotemic@gmail.com>` as
author and committer, retaining the agent co-author trailer. Their source
trees, parents and commit messages are identical, so existing mathematical
validation is reused without any Lean rebuild. Original validated heads →
corrected heads:

- `2ea50b9dfd66fdf9fe725399023ec5b29afeb716` → `8af8fb271a5ab7acde93bf1ad9806bd0de4dc636` (`d19-left`).
- `204af2a3734a69a4bf32f00b70be15866bdae11d` → `6a30bfaebc5896a18c8045b78582f6dcc46fc6be` (`d16-frames`).
- `d4d7722113497e8ad86f27d2d7b65333ad7682b6` → `14d1e51111524a2a3d8b071c262d1d5758dbc963` (`coercive-unit`).
- `c2ad4ba50d6eb65c2e5cfc49ec9a8322e0f2c912` → `af618df07e144de2386ed4e7b744526269d211c4` (`ritz-tangent`).

### PR #26824 index generality repair

The [generality finding](https://github.com/TauCetiProject/TauCeti/pull/26824#discussion_r4449643540)
on `6a30bfaebc5896a18c8045b78582f6dcc46fc6be` requested arbitrary finite
indices in five ordered-eigenframe theorems. Repair `8e38c87a53ba48b098477b0986fbef4a3bbb24bc`
generalizes the span, pointwise residual, two residual-sum bounds and the sine
endpoint. The pointwise identity needs no finiteness assumption, and span
identification infers finiteness from the embedding into `Fin n`. Only sums
and explicit cardinality factors request a `Fintype`. The canonical consumer
now uses the finset subtype directly, without reindexing through `Fin`.
Focused warning-as-error compilation and full source header/text style checks
pass; this records a submitted repair, not upstream integration or approval
of the new head. The original donor attribution and license are unchanged.

### PR #26821 coercive API review repair

Repair `339f5b641484cb54b98bf4af0b7c0e199f5e494d` addresses the
[reuse](https://github.com/TauCetiProject/TauCeti/pull/26821#discussion_r4449785063),
[placement](https://github.com/TauCetiProject/TauCeti/pull/26821#discussion_r4449785269),
and [naming](https://github.com/TauCetiProject/TauCeti/pull/26821#discussion_r4449785693)
findings on `14d1e51111524a2a3d8b071c262d1d5758dbc963`. The inverse proof
now directly applies Mathlib's stronger
`ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`, rather than
constructing a real Lax–Milgram equivalence. The sole import is `Positive`,
and the norm bound is renamed `mul_norm_le_norm_apply_of_coercive`, with no
alias. The arbitrary-real-constant, incomplete-space norm scope and arbitrary
Hilbert-space unit/spectral scopes are unchanged. Source theorem spellings,
authors, source anchors and license above remain provenance records. Fresh
focused warning-as-error compilation (5511 jobs) and full header/text style
checks pass; a submitted repair is not upstream acceptance.

### November 3: SA-B51 omission corrected

The item index previously said `needs_mapping`, despite the exact native
change-of-variables API already being in the consumed pin. Both conclusions
of the printed target were checked against `integral_map` and `map_diag`.
GitHub compare confirms integration `7b62c6ac0b3224fcfaba51e714776c6aa505b05d`
is an ancestor of pin `463ab293070d4cb355d0a0e036469464070088bc` (merge base
is the integration, behind count zero). This is an independent implementation
and a roadmap-accounting correction, not a new PR or a dependency update.

### PR #26823 documentation and proof-factoring repair

Repair `5e7e4d2b2feee29968641a2c4db0b80951b1d501` addresses the target-Gram quantity wording and extracted
pointwise perturbation bound requested in
[documentation](https://github.com/TauCetiProject/TauCeti/pull/26823#discussion_r4450136100)
and [proof quality](https://github.com/TauCetiProject/TauCeti/pull/26823#discussion_r4450136304).
The new helper `LinearMap.norm_self_comp_adjoint_sub_self_comp_adjoint_apply_le`
lives in `Gram/Perturbation.lean`; it needs a nontrivial source to infer the
constant signs, and the endpoint keeps its subsingleton-source proof. The gap
is between target-Gram eigenvalues, not their squares. Focused compilation of
both changed modules (5839 jobs) and full header/text style pass. This records
a pushed repair with unchanged endpoint scope, not upstream acceptance.
The earlier selected campaign table retains its original observation time.

### November 3: canonical consumption after the next accepted-main update

DKPS now consumes accepted TauCeti `ae590cc45dab074fb3ce5b25574d91e8d7d4ed87`,
with its exact Mathlib `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` and
Lean `v4.36.0-rc2` inputs. This is dependency consumption, not a back-copy of
accepted implementations into the donor layer. The November wave submission
records above remain submission history; this update does not count those open
PR branches as accepted APIs.

| Original local API / source at `b9563e518` | Canonical replacement | Disposition and lineage |
| --- | --- | --- |
| `ForTauCeti/Analysis/InnerProductSpace/CoerciveUnit.lean:TauCeti.ContinuousLinearMap.isUnit_of_coercive` | Mathlib `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` in `Analysis/InnerProductSpace/Positive.lean` | Delete the local closed-range proof and forwarding declaration. Every maintained caller uses the native criterion, viewing positive real c in NNReal and using `RCLike.re_le_norm`. Arbitrary RCLike, complete Hilbert space and carrier-universe scope remain. The established paper name `DavisKahan1970.bounded_coercive_isUnit` remains a source-facing theorem with that reduction. Mathlib's criterion was already present at the previous pin; no DKPS proof ancestry is claimed. |
| `ForTauCeti/Analysis/InnerProductSpace/Sylvester/SpectralDistance.lean:TauCeti.{kyFan_sylvester_le_of_spectralDistance,uiNorm_sylvester_le_of_spectralDistance}` | `ContinuousLinearMap.mul_kyFanSum_le_pi_div_two_mul_kyFanSum_sylvester_apply` and `TauCeti.UnitarilyInvariantSeminorm.mul_map_le_pi_div_two_mul_map_sylvester_apply`, `UnitarilyInvariantSeminorm/Sylvester/Pairwise.lean` | Delete both local foundations; use native rectangular RCLike results directly in the finite-orbit and residual reductions. Native gap predicates and continuous carriers are bridged explicitly. Independent #24932, integration `e87be712e119978b7802ab9f8820d7e727d8264c`; roadmap implemented by others, not acceptance of our closed #19242. |
| `ForTauCeti/Analysis/InnerProductSpace/SinTheta/Perturbation.lean:TauCeti.sinTheta_perturbation_le_of_spectralDistance` | `TauCeti.UnitarilyInvariantSeminorm.mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub`, `UnitarilyInvariantSeminorm/SinTheta/Pairwise.lean` | Delete the facade and its domain-transport proof; the YWS Hermitian-dilation consumer applies the native result directly. Same independent #24932 integration. |
| `DavisKahan/FiniteDimensional/DoubleAngle/SinTheta.lean:TauCeti.UnitarilyInvariantSeminorm.sin_two_theta_starProjection_le` and `TauCeti.DavisKahan.FiniteDimensional.sinTwoTheta_perturbation_le` | `TauCeti.UnitarilyInvariantSeminorm.mul_map_sinTwoAngleOperator_le_two_mul_map_sub`, `UnitarilyInvariantSeminorm/SinTheta/DoubleAngle.lean` | Preserve the paper-facing formulas, positive-gap assumptions and existing completeness argument; replace their proofs with native applications and explicit scaling. Independent #25082, integration `1f807372cedc313075098a15bcf4feb062506de7`; roadmap implemented by others. |

Original coercive donor attribution is Jon Crall / Claude Fable 5, Kitware
2026, Apache-2.0; its pre-ForTauCeti anchor is `00ca5e1:ForMathlib` as recorded
in the maintained header. The Sylvester and sine donors credit Jon Crall /
GPT 5.6 High, Kitware 2026, Apache-2.0, with the earlier DavisKahan source
paths retained in the extraction manifest. The double-angle development credits
Claude Fable 5 and retains its source-facing home and history. Native pairwise
and double-angle files credit The Tau Ceti contributors, Apache-2.0. Mathlib
`Positive.lean` credits Anatole Dedecker, copyright 2022, Apache-2.0. Matching
roadmap obligations do not turn independent proofs into adaptations.

The arbitrary-real coercive lower norm bound, inverse-norm and inverse-algebra
extras remain. The rectangular finite unitary-orbit certificates now consume the
native Ky Fan estimate; their finite-certificate conclusions, the coefficient
identity and sharp constant-one Frobenius bound remain. The coordinate
reciprocal-multiplier APIs and their distinct certificate/counterexample scope
are not declared superseded. The sharper mirror/reflection-defect double-angle
bound remains. Unbounded/domain-aware and incomplete-space results retain their
original scope. This is not a full-paper completion claim.

Compatibility with the coherent pin also requires using Mathlib's
`Integrable.exists_boundedContinuous_integral_sub_le` directly in the Borel
pair approximation, after #22879 replaced the former TauCeti one-measure helper,
and the generalized `tsum_le_tsum` spelling in place of deprecated
`ENNReal.tsum_le_tsum`. Neither change adds a theorem or changes a conclusion.
The obsolete ordinary-Sylvester comparator target is retired; the distinct
finite-orbit certificate challenge remains.

Additional pin compatibility: consume the generalized trace module at
`TauCeti.Topology.Algebra.Module.Trace` (#23859, integration
`a62058f202b1b575eca5f8e91d0518898d4247e3`) and the general eigenvector
exponential law `ContinuousLinearMap.exp_apply_of_apply_eq_smul` (#25085,
`38d17e4287b9a4d2fdc68af376fffbd66081adcd`). The projection exponential
consumer now applies that law to the scaled projection directly. The remaining
compatibility edits use the generalized extended-real sum APIs, the current
strong-induction branch name, and remove a tactic that the new simplifier
already discharges. These are API/linter repairs, not additional roadmap
completion claims.
The matrix Weyl-bound regression also follows the `Eigenvalues.Basic` module
split from #24712 (`72b54088f1f9a0398346f4b3610b67a875f1f3e7`); its tested
statement and zero-dimensional scope are unchanged.

Validation of this consumption checkpoint (compiler warnings treated as errors):
focused mathematics build, 7,690 jobs; focused pin-compatibility builds, 7,876
and 18,728 jobs; full default build, 21,657 jobs; `Challenge`, 19,905 jobs.
All final builds passed without warnings using `LEAN_NUM_THREADS=8` and CPU
affinity `0-7`. Final VM logs are `/tmp/dkps-canonical-consume-focused12.log`,
`/tmp/dkps-canonical-consume-compat-focused.log`,
`/tmp/dkps-canonical-consume-compat-focused2.log`,
`/tmp/dkps-canonical-consume-full3.log`, and
`/tmp/dkps-canonical-consume-challenge1.log`. Earlier attempts diagnosed the
compatibility failures; they are not green evidence. The affected finite-orbit
comparator matches the complete type and raw universe signature with
`--no-build` (`/tmp/dkps-canonical-comparator.log`), and its dependency audit
reports only `propext`, `Classical.choice`, and `Quot.sound`. No full external
comparator run is claimed. The import-layer check reports zero violations.
The static name-drift scan retains the prior 38 external-name/historical-map
findings; it is not reported green. Source-result boundaries and completion
certification are unchanged.

### November 3: consume accepted SSP-D16 arbitrary ordered eigenframes (#26824)

At 2026-11-03T17:22:24Z, direct PR metadata reports #26824 closed with a
`[Merged by Bors]` title and `merged=false`. Accepted TauCeti main independently
confirms integration `dc24e4e61e56332f931351d15e4821fb2db763f7`. This integration
is an ancestor of the new consumed pin
`ddf6493515728b8f1caee2a41acc40f31644ef08`. Mathlib
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e` and Lean `v4.36.0-rc2` are unchanged.
The four other previously pending campaign PRs, #20359/#26821/#26822/#26823,
were individually checked and remain open; this is not a fresh whole-campaign
PR enumeration or review audit. The D16 acceptance prerequisite for D17/D18 is
now met; no additional PR preparation is part of this consumption slice.

This is an **explicit DKPS adaptation/generalization**, not independent work
on the same roadmap node. The accepted commit and module documentation cite
DKPS `4138aafdf` and preserve the Kitware 2026 / Apache-2.0 provenance:
`Spectral/EigenFrame.lean` credits Jon Crall, Claude Opus 5 and GPT-6;
`Core/Residual.lean` and `Core/Statistics.lean` development is credited to
Jon Crall and GPT 5.6 High in the accepted port. The maintained pre-retirement
`Core/Residual.lean` header also credits Claude Opus 4.8; that ancestry and
header are preserved. The pre-retirement current
sources are those same maintained paths at DKPS `114b6dd42`.

| Original local declaration | Accepted canonical declaration | Local disposition |
| --- | --- | --- |
| `LinearMap.IsSymmetric.IsOrderedEigenframe.span_eq_spanIndices` in `ForTauCeti/Analysis/InnerProductSpace/Spectral/EigenFrame.lean` | Same qualified name in `TauCeti/Analysis/InnerProductSpace/Spectral/Eigenframe.lean` | Delete the local proof; its gap consequence uses the native theorem directly. |
| `YuWangSamworth2015.sum_sq_norm_apply_orthonormal_le` | `LinearMap.sum_sq_norm_apply_orthonormal_le` | Delete the local symmetric compression proof; native Frobenius owns the stronger rectangular result. |
| `YuWangSamworth2015.frameResidual_eq` | `LinearMap.IsSymmetric.frameResidual_eq` | Delete local identity; use native `YuWangSamworth/FrameResidual.lean`. |
| `YuWangSamworth2015.sum_sq_norm_frameResidual_le` | `LinearMap.IsSymmetric.sum_sq_norm_frameResidual_le` | Delete local Frobenius residual engine. |
| `YuWangSamworth2015.sum_sq_norm_frameResidual_le_of_opNorm` | `LinearMap.IsSymmetric.sum_sq_norm_frameResidual_le_of_opNorm` | Delete local operator residual engine and its now-unused private index-sum helper. |
| `YuWangSamworth2015.yuWangSamworth_sinTheta_frame_le` | `LinearMap.IsSymmetric.sinThetaFrobenius_orderedEigenframe_le` | Keep the paper-facing name and exact `Fin d` formula; its proof is a direct native application with `Fintype.card_fin`. |

All original scalar, dimension, zero-rank and population-gap cases are covered.
The accepted span and pointwise residual statements allow arbitrary indices
without an explicit finiteness binder; the embedding supplies finiteness for
the span proof. Residual sums and the sine endpoint use arbitrary finite
indices. The sample eigenframes still vary freely inside repeated eigenspaces;
no sample gap is introduced. Generic compression permits rectangular maps and
an arbitrary inner-product codomain, with no completeness premise. This is a
strict generalization of the retired symmetric endomorphism helper.

The sharper residual/aligned-frame conclusions and the local
`PointInternalGap` consequence remain. The paper source census now points to
the native residual/compression declarations; its source-facing Theorem 2
wrapper and completion judgement are unchanged. Historical submission and
review observations above keep their original dates and are superseded here
for integration/consumption status.

Validation of the SSP-D16 consumption checkpoint: focused build (7,116 jobs),
full default build (21,661 jobs), and Challenge (19,907 jobs) passed without
warnings, sequentially, using `LEAN_NUM_THREADS=8` and CPU affinity `0-7`.
Final VM logs are `/tmp/dkps-d16-consume-focused1.log`,
`/tmp/dkps-d16-consume-full1.log`, and
`/tmp/dkps-d16-consume-challenge.log`. The import policy reports zero violations.
The YWS census compiler probe resolves **202/202** cited declarations through
`import YuWangSamworth2015` (`/tmp/dkps-d16-census-probe2.log`); its existing
source-census checker and generated-view check pass.

The first probe additionally exposed 17 stale names left by earlier
migrations, separate from this PR: Frobenius-sine/principal-sine names, explicit
residual identities/bounds, renamed intrinsic-gap examples, retired singular-gap
aliases, and Hermitian-dilation names. The source census now points to their
actual existing owners. Removed data aliases are represented by the native
formulas or `PointInternalGap` applied to the existing Gram operators, not
recreated. This is registry maintenance, not additional mathematics delivered
by #26824. No Lean rebuild was repeated for those documentation/data-only
repairs. The static name-drift check retains the same 38 known findings and
is not reported green; no source semantic recertification is claimed.

The first push encountered concurrent remote work through `85ed2b98f`.
Rebase preserved those manuscript and Davis--Kahan source-scope changes and
applied this migration without code conflicts. The derived accounting totals
were regenerated by the real publication tool from the merged ledger. The
combined main then passed a fresh incremental default build (21,673 jobs) and
Challenge (19,921 jobs), without warnings. Final combined-head logs are
`/tmp/dkps-d16-consume-combined-full.log` and
`/tmp/dkps-d16-consume-combined-challenge.log`. The earlier YWS census probe
remains applicable: the incoming work did not change that package or its
registered declarations.

## Ritz-residual tangent CI repair — November 3, 2026

[#26822](https://github.com/TauCetiProject/TauCeti/pull/26822), SSP-C28/C29,
is repaired at `47d0b3c42adffada679fdadc738d2fc862d79c0b`.
The previous head `af618df07e144de2386ed4e7b744526269d211c4` failed
[CI run 41554723564](https://github.com/TauCetiProject/TauCeti/actions/runs/41554723564)
with one new environment-linter violation. A local run of the 13 default
environment linters identifies `unusedArguments` on the private
`isTransverse_of_tanThetaIntervalGap`: its `[U.HasOrthogonalProjection]`
binder is unused. Removing that binder generalizes the private helper;
the two public tangent/residual and right-angle-exclusion statements are unchanged.

The focused warning-as-error build passed (5783 jobs); all 13 default
environment linters then passed over 893 imported TauCeti declarations plus
399 generated declarations. Full header/text style passed. These local checks
do not certify the entire upstream sandbox/audit pipeline or reviewer approval.
No public API, proof provenance, DKPS source, or dependency pin changed.
The existing shared Ritz packet contains the repaired branch bundle, source
patch, SHA-bound self-review, and before/after lint logs. Upstream CI/review
on the new head remains pending; this is a repair of an existing submission,
not accepted integration or another roadmap delivery.

## Ritz-residual tangent review repairs — November 3, 2026

[#26822](https://github.com/TauCetiProject/TauCeti/pull/26822) is repaired at
`a6c3d4bfb1ac94a0cc05a04b9207fb11c632d727`, followed by precise helper provenance
at `eb2a55583073cd896eaff219dc98ffa80254999c`. The four findings reviewed
`47d0b3c42adffada679fdadc738d2fc862d79c0b`; earlier approvals are not approvals
of the repaired source.

- [Reuse](https://github.com/TauCetiProject/TauCeti/pull/26822#discussion_r4459519222):
  use `principalTangents_apply_eq_div` and `Orthonormal.comp` with injective
  finite-prefix indices, removing the corresponding duplicate arguments.
- [API design](https://github.com/TauCetiProject/TauCeti/pull/26822#discussion_r4459519564):
  remove four private helpers from the application and expose them as follows.
- [Generality](https://github.com/TauCetiProject/TauCeti/pull/26822#discussion_r4459519914):
  both endpoints and every spectral helper now require only an upper compression
  bound `PointSpectrumIn ... (Set.Iic α)`; no lower bound `β` is supplied.
- [Documentation](https://github.com/TauCetiProject/TauCeti/pull/26822#discussion_r4459520280):
  the Ky Fan root docstring now includes the gap factor `δ`.

| Original helper / donor anchor | Proposed canonical public declaration | Scope / proof descent |
| --- | --- | --- |
| `adjoint_comp_ritzResidual_eq_zero`, `ForTauCeti/Analysis/InnerProductSpace/Residual/Ritz.lean` | `LinearMap.adjoint_comp_ritzResidual_eq_zero`, `RayleighRitz.lean` | Finite-dimensional linear-map formulation; the new proof reduces to accepted `ContinuousLinearMap.adjoint_comp_sylvester_compression`, rather than copying the donor's inner-product proof. |
| `sylvester_sinThetaEmbedding_eq_projectedResidual`, `ForTauCeti/Analysis/InnerProductSpace/Residual/AngleEmbedding.lean` | `LinearMap.IsSymmetric.sylvester_starProjection_orthogonal_comp`, `InvariantSubspace.lean` | Arbitrary source module and linear trial map; no isometry, source inner product or finite-dimensionality. Proof uses invariant-projection commutation. |
| `singularValues_sinThetaEmbedding_lt_one_of_isTransverse`, `DavisKahan/FiniteDimensional/TanTheta/RitzResidual.lean` | `Submodule.singularValues_starProjection_orthogonal_comp_lt_one_of_disjoint`, `Projection/Acute.lean` | Explicit donor adaptation to native principal-sine APIs, now all natural indices including the padded tail. |
| `adjoint_apply_sinTheta_leftSingularVector`, same donor module | `Submodule.adjoint_apply_leftSingularVector_starProjection_orthogonal_comp`, `Projection/PrincipalAngle.lean` | Explicit donor adaptation; the trial map is any linear map, including nonisometries, and zero singular values are covered. |

The donor authors/license remain Jon Crall / GPT 5.6 High, Kitware 2026,
Apache-2.0, with original Tau Ceti module credits preserved. The endpoint's
normalized-witness/scalar/Ky Fan proof remains adapted donor mathematics; using
accepted prerequisites does not establish their DKPS proof ancestry.
Focused warning-as-error compilation (5783 jobs), all 13 default environment
linters (893 declarations plus 399 generated), and full header/text style pass.
The shared packet is refreshed with exact-head bundle/patch, source review,
compiler/lint evidence and the six-declaration/five-file description. The body
needs the host's `waves/2026-11-02/ritz-tangent/update-pr-body.sh` because the
connector returns HTTP 403 for body edits. Upstream CI/re-review remains pending;
this is still a submitted PR, not integration. No local paper-scope theorem or
DKPS dependency pin is changed by this repair.

## November 4 UTC: accepted coercive API consumption (#26821)

The accepted main-history integration is
`d6c3a1ba75228691ecd81d6fd8c89ad620b322eb`. Git ancestry and GitHub comparison
both verify it is reachable from `11a5574886a7b084337236bb1f858406b483c6cc`
(merge base equals the integration, behind-by zero). GitHub's Bors-closed PR
metadata has no native merge timestamp; the title alone is not the evidence.
The DKPS Tau Ceti pin advances to that accepted main; Mathlib remains
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e`, Lean v4.36.0-rc2.

| Retired declaration and original source | Direct accepted replacement | Scope and provenance |
| --- | --- | --- |
| `TauCeti.ContinuousLinearMap.norm_smul_le_norm_apply_of_coercive`, `ForTauCeti/Analysis/InnerProductSpace/CoerciveUnit.lean` | `ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive`, `TauCeti/Analysis/InnerProductSpace/Coercive.lean` | Arbitrary real constant, RCLike scalar, no completeness or finite-dimensionality. Explicit donor norm-bound adaptation, Jon Crall / Claude Fable 5, Kitware 2026 Apache-2.0. `FilledTruncation` uses it directly. |
| `TauCeti.DavisKahan.spectrum_re_lower_of_coercive`, `DavisKahan/InfiniteDimensional/TanTwoTheta/QuarterAcuteFormGap.lean` | `ContinuousLinearMap.le_re_of_mem_spectrum_of_coercive`, same native module | Arbitrary complex Hilbert space and real constant; no self-adjointness. Native result removes the old wrapper's unused positivity argument. The shift proof is adapted from Jon Crall / OpenAI GPT-5.6 Thinking / Claude Opus 5, Kitware 2026 Apache-2.0. |

The accepted `ContinuousLinearMap.isUnit_of_coercive` proof applies Mathlib's
older `isUnit_of_forall_le_norm_inner_map`; that dependency use does not assign
Mathlib proof ancestry to DKPS. Existing direct Mathlib consumers already avoid
the retired local unit facade. The positive inverse-norm and inverse-algebra
extras remain unmerged donors in CoerciveUnit. The paper's public quarter-acute
theorem keeps its signature and scope. No compatibility aliases are introduced.

Validation, without warnings: focused build 7474 jobs, full default build
21675 jobs (`/tmp/dkps-coercive-consume-full.log`), and Challenge 19923 jobs
(`/tmp/dkps-coercive-consume-challenge.log`). Those logs belong to this VM;
the shared campaign records the durable results and the exact pins. The root
`.lake` bind mount remains VM-local ext4; unrelated manuscript work is preserved.
#26824 was already consumed. #20359/#26822/#26823 are still open in the selected
live observation. D17/D18 now have their accepted D16 prerequisite, and the C31
complex quarter-angle donor can consume the accepted spectral half-plane API;
the next wave must distinguish that complex branch from the full real/complex
roadmap target.

## November 4 UTC: next independent prepared wave

The accepted #26824 and #26821 prerequisites unblock the following source-backed
ports from authoritative DKPS `f2c642523de7e991eeb1ae3d83983111baf70141`.
They are prepared/pushed branches with **PR creation pending the host**, not
new accepted results or already-open PRs. All use accepted base
`11a5574886a7b084337236bb1f858406b483c6cc`, Mathlib
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e`, Lean v4.36.0-rc2.

| Scope | Branch / checked head | Original source → canonical declarations | Scope distinctions |
| --- | --- | --- | --- |
| SSP-D17 | `port-ssp-d17-population-alignment` / `ce5bce7a364740837552d94e7c34a50cba0518e1` | `YuWangSamworth2015.Core.Statistics` → `LinearMap.IsSymmetric.exists_orthonormal_span_eq_sqrt_sum_norm_sub_sq_le_of_orderedEigenframe` | RCLike, arbitrary finite index type including empty; supplied population frame fixed, aligned sample frame has the same span; population-only gap, no sample simplicity. Preserve the stronger explicit-coordinate unitary/selected-witness mathematics in Core/Procrustes. |
| SSP-D18 | `port-ssp-d18-single-eigenvector` / `207829169d7f6ba6d9f26ecb6d3d893911f3cccc` | `YuWangSamworth2015.Core.Statistics` → `LinearMap.IsSymmetric.exists_norm_eq_one_and_norm_smul_sub_eigenvector_le` | RCLike, arbitrary unit eigenvectors at the same sorted index; only population separation; unit phase/sign with discrepancy at most 2 sqrt(2) times operator perturbation norm divided by the gap. Independent of the new D17 branch. |
| SSP-C31 (complex bounded-operator branch only) | `port-ssp-c31-complex-quarter-acute` / `2087ee27edc3139a5841200defd1f1e8b1b55017` | `DavisKahan.InfiniteDimensional.TanTwoTheta.QuarterAcuteFormGap` → `Submodule.projectionGap_lt_sqrt_two_div_two_of_orderedFormGap; Submodule.reflection_centered_form_lower; Submodule.reflection_comp_eq_neg_comp_of_maps_orthogonal` | Arbitrary complete complex Hilbert space, including zero; no finite-dimensionality, separability, norm attainment or small perturbation. Full off-diagonality and common ordered form bounds imply projectionGap < sqrt(2)/2. The form estimate is in QuadraticForm/Reflection; anticommutation is in the canonical Reflection module, both RCLike and without completeness. The real-scalar transfer remains separate; do not mark full C31 complete. |

D17/D18 preserve the original Statistics.lean names and Jon Crall / GPT 5.6 High,
Kitware 2026 Apache-2.0 provenance. Their native Procrustes dependency #16047 was
independently developed; using it does not assign its proof DKPS ancestry.
C31 retains Jon Crall / OpenAI GPT-5.6 Thinking / Claude Opus 5, Kitware 2026
Apache-2.0 provenance for the reflected-center, anticommutation and full complex
Lyapunov/similarity/CFC proof. Its native spectral half-plane/inverse facts are
from accepted #26821; native reflections, functional calculus and spectrum
transport are consumed directly. No new reflection factory or private general
infrastructure is retained in the application.

Each independent endpoint was warning-as-error built (D17: 5999 jobs; D18: 5999;
complex C31: 6391), then passed the 13 default environment linters and full
header/text style. Exact-head logs, source patches/bundles, PR bodies and ten
source-review observations are in `tauceti-dkps-campaign/waves/2026-11-03/`.
The source review is the permitted sole-agent self-review fallback, not another
agent or upstream approval. VM structural preflight has one environmental
blocker only: gh is unavailable. The host runs the live authenticated gate and
PR creation via `bash waves/2026-11-03/submit.sh --submit`, without Lake builds,
cache downloads or repeated style checks.

The real C31 transfer remains an obligation after the complex root is accepted;
this wave does not declare the full real/complex target complete. No local
paper wrappers, chosen polar witnesses, stronger coordinate API or unmerged
donor mathematics is retired on the strength of these unaccepted branches.
The selected live author search still has #20359/#26822/#26823 open; #26821 and
#26824 are accepted on main. The existing campaign census records both the
acceptances and the three prepared payloads without inventing future PR numbers.
No representation-PVM constructor changed in the accepted-pin delta, so the
B05 → E01 → E35 chain remains blocked; B12/B16 keep their earlier dispositions.

### 2026-11-04 — accepted SSP-D19 left orientation

[#26823](https://github.com/TauCetiProject/TauCeti/pull/26823) landed as
`da52bf5aeea9c373030f4a29061f8a5dc2658b39`; GitHub compare and local Git both
verify its ancestry in main `5f78b5307b932e1e2ac7848dc7d4fedc6a52d6c1`.
GitHub's native merge timestamp remains null under Bors; closure alone is not
the evidence. The dependency pin now includes both accepted declarations:

- `LinearMap.norm_self_comp_adjoint_sub_self_comp_adjoint_apply_le` in
  `Gram/Perturbation.lean`: pointwise target-Gram perturbation, nontrivial source.
- `LinearMap.sq_mul_sum_sum_norm_inner_self_comp_adjoint_eigenvectorBasis_sq_le_four_mul_card_mul_sq`
  in `YuWangSamworth/SingularVectors.lean`: squared population-gap overlap,
  arbitrary finite block, RCLike, independent source/target, including zero gap
  and zero source via an explicit branch.

These are DKPS adaptations (Kitware 2026, Apache-2.0; original anchors
`4138aafdf:YuWangSamworth2015/YuWangSamworth2015/Rectangular/Theorem4.lean`,
Jon Crall / GPT 5.6 High), with the reusable helper extracted in review repair
`5e7e4d2b2feee29968641a2c4db0b80951b1d501`. The inherited source-Gram helper
separately retains Jon Crall / Claude Opus 4.8 attribution.

`Core/SingularSubspace.lean` already imports the native module directly.
No further local proof is displaced: `Rectangular/FrobeniusGram.lean` already
uses the accepted continuous-linear-map Gram norm estimate, while `Theorem4`
retains the stronger Frobenius minimum, arbitrary ordered frames, aligned-basis
conclusions and source-specific rank-boundary correction. A chosen-eigenbasis
squared-overlap estimate does not replace these conclusions. No forwarding
alias was added and no broader paper theorem was deleted.

Mathlib stays `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`; Lean stays
`v4.36.0-rc2`. The prepared D17 alignment branch was submitted as #27798 and
is still open; #20359 and #26822 also remain open. This is a selected campaign
metadata/source comparison, not a complete audit of other authors' roadmap work.

The follow-up live open-author query also found #27799 (D18 single-eigenvector
phase alignment) and #27804 (complex C31 quarter-acute branch), submitted from
the existing shared packets. All three new wave PRs are open, not accepted;
retain their local proofs until an actual accepted replacement is available.

Validation at the new pin, serial with `LEAN_NUM_THREADS=8` and CPU affinity
`0-7`, warnings treated as failures: focused `Core.SingularSubspace` and
`Rectangular.Theorem4` build (7,156 jobs), full default build (21,675 jobs),
and `Challenge` (19,923 jobs), all successful without warnings. The accepted
`Gram.Perturbation` and `YuWangSamworth.SingularVectors` modules were compiled
by the focused build. `.lake` was verified bind-mounted on VM-local ext4.
The resource tally hook was installed idempotently and verified armed.

### 2026-11-04 — D18 review repair and partial representation-PVM acceptance

D18 [#27799](https://github.com/TauCetiProject/TauCeti/pull/27799) repair
`46fb9c359d6b5b7d6c7dea1ff1bb6c1b27a02b99` replaces the local singleton
orthonormality calculation with Mathlib `orthonormal_subsingleton_iff` and
removes transient acceptance/parallel-work wording from the module docstring.
The [reuse](https://github.com/TauCetiProject/TauCeti/pull/27799#discussion_r4469516774)
and [documentation](https://github.com/TauCetiProject/TauCeti/pull/27799#discussion_r4469517240)
findings reviewed `207829169d7f6ba6d9f26ecb6d3d893911f3cccc`.
The exact RCLike unit-eigenvector statement, population-only gap, phase/sign
alignment, authors/license and source ancestry are unchanged. Fresh focused
compilation (5,999 jobs), all 13 environment linters and full header/text style
passed; the fix is pushed, but fresh upstream approval is not claimed.

External [#26244](https://github.com/TauCetiProject/TauCeti/pull/26244) is accepted
at `9daaf19aa819a5545147cb476eddbff344ee43cc`. Local Git and GitHub compare
verify its ancestry in main `52f9d081237dadaf6d4eae13629281f7faa37d54`;
it is also already included in DKPS's existing `5f78b5307b...` dependency pin.
This is **roadmap implemented by others**, with no DKPS proof adaptation
established: the PR author is `tauceti-ai-for-science`, source headers credit
Tau Ceti contributors, copyright 2026, Apache-2.0. DKPS roadmap provenance does
not assign donor-proof ancestry to this implementation.

The accepted `ProjValMeasure/Representation/PolarizedMeasure.lean` and
`BorelOperator.lean` provide `StarAlgHom.representationPolarizedMeasure` and
`StarAlgHom.representationBorelOperator`: polarized finite regular measures,
a complex-linear bounded Borel operator with a factor-two norm bound, and
agreement with the continuous representation. They do **not** yet supply the
weighted matrix-element identity, multiplicativity, contractivity, indicator
projection/countable-additivity laws or `ProjValMeasure.ofRepresentation`.
The accepted commit explicitly leaves these next steps open, including the
change-of-density prerequisite #25747. Exact current sources and the SA-B59 /
SA-B05 roadmap signatures were compared: B05 → E01 → E35 remains blocked.
No new unblocked source-backed intent PR was identified; no extra PR was
created and no local Borel/PVM engine was retired from this partial acceptance.
The dependency pin and Lean sources here are unchanged by this review update.

### 2026-11-04 — complex C31 review repair

[#27804](https://github.com/TauCetiProject/TauCeti/pull/27804) repair
`11c98391c9cf41a48679db23875d5437ed41d0cd` addresses the
[reuse](https://github.com/TauCetiProject/TauCeti/pull/27804#discussion_r4469878801)
and [proof-quality](https://github.com/TauCetiProject/TauCeti/pull/27804#discussion_r4469879137)
findings on `2087ee27edc3139a5841200defd1f1e8b1b55017`.
Six reflection membership calculations now invoke Mathlib directly. Three
previously local arguments are public preliminary facts in their owning modules:

- `ContinuousLinearMap.coercive_conj_of_lyapunov` in `Coercive`: if `C=R²`,
  self-adjoint `R` and `Rinv` are two-sided inverses, and `CW+W†C=2B`, a
  nonnegative form lower bound `δ` for `B` yields `δ/(1+‖R‖²)` for `RWRinv`.
  This is RCLike-generic, needs completeness, permits the zero space and `δ=0`,
  and does not assume the chosen factor is positive.
- `ContinuousLinearMap.nonneg_add_star_sub_smul_of_spectrum_re` in
  `ContinuousFunctionalCalculus`: a real-part spectral bound `a` for a normal
  complex bounded operator gives `W+W†≥2aI`, with arbitrary real `a`.
- `Submodule.reflection_comp_add_comp_reflection` in `Reflection`:
  `R_V R_U + R_U R_V = 2I - 4(P_U-P_V)²`, RCLike without completeness.

The endpoint now invokes these lemmas and uses named conjugation and
inverse-equivalence evaluation APIs. Its complex Hilbert-space signature,
zero-dimensional branch and strict projection-gap conclusion are unchanged;
full real/complex C31 remains partial. These are extractions/generalizations of
the same DKPS Lyapunov/similarity/CFC proof, original anchor
`f2c642523: DavisKahan/InfiniteDimensional/TanTwoTheta/QuarterAcuteFormGap.lean`,
Jon Crall / OpenAI GPT-5.6 Thinking / Claude Opus 5, Kitware 2026, Apache-2.0.
Prior Tau Ceti credits are preserved in the extended canonical modules.

All five changed modules passed focused warning-as-error compilation (6,391
jobs), all 13 environment linters (234 declarations plus 207 generated) and full
header/text style (23,975 files). The repair is pushed; fresh upstream approval
is not claimed. The expanded six-API/five-file PR body is saved in the shared
campaign packet, but the connector rejected its metadata edit with 403. Run
`waves/2026-11-03/c31-complex/update-pr-body.sh` from the campaign repository on
the authenticated host to synchronize it without a build. Root Lean sources
and dependency pins remain unchanged; no unaccepted donor proof was retired.

### 2026-11-04 — full status capture and roadmap implementations by others

The completed host captures were reconciled with accepted TauCeti main
`52f9d081237dadaf6d4eae13629281f7faa37d54` (24,442 reachable commits,
non-shallow). Roadmap main `a0ad405e151ff6e42b3c5e372ac3f24e168ad68f`
has byte-identical READMEs for all nine operator-theory families compared with
the previous reviewed pin. The campaign's existing
`intention_776_ledger.json`, per-item JSON/CSV and
`docs/INTENTION_776_ATTRIBUTION.md` now record **699 accepted coverage claims
among 899 atomic targets**. The remaining 200 include open, partial and unmapped
work, not 200 established mathematical gaps. Six additional compound Toeplitz
milestones remain unassessed. This is a selected native-type reconciliation,
not a fresh semantic audit of every target or a full-paper completion claim.

The author split is 99 targets with only Erotemic completion PRs, 593 only
other contributors' PRs, one with both, and six without verified introducing
PR attribution (OI-A37, MSS-A01–A03, MSS-B01–B02). Sixteen previously accepted
items had their introducing PRs resolved; that attribution repair does not
increase mathematical coverage. The global campaign report previously read a
frozen October mapping; it now reads the current manually reviewed index.
The archived mapping is preserved.

All 169 OperatorIdeals targets now have accepted coverage claims. Newly mapped
existing APIs include approximation-number rank/compactness and adjoint laws,
finite diagonal attainment and infinite diagonal formulas, Ky Fan elementary
laws, symmetric gauges and operator-ideal carriers. Their introducing PRs and
scope distinctions are recorded in the existing campaign reconciliation
`proof/campaign/reconciliations/2026-11-04-inventory.json`, including independent
rectangular universes, noncompact decreasing-merge plateaus and the supplied
ordered diagonal basis. **Roadmap implemented by others** counts as delivery of
the DKPS-derived roadmap; a common target does not establish donor proof descent.

Selected spectral coverage additions, verified against native types and
integration ancestry, are:

| Accepted PR | Roadmap coverage recorded | Provenance distinction |
|---|---|---|
| [#20112](https://github.com/TauCetiProject/TauCeti/pull/20112) | SA-B46–47: PVM indicator recovery and integral norm bound | Submitted by `tauceti-ai-for-science`; extends the previously mapped B44 integration. |
| [#20284](https://github.com/TauCetiProject/TauCeti/pull/20284) | SA-C29–33: direct sums of partial maps, domains, evaluation, density and closedness | Submitted by `tauceti-ai-for-science`; native arbitrary-`p` products include Hilbert `p=2`. |
| [#20712](https://github.com/TauCetiProject/TauCeti/pull/20712) | SA-B50/B52–53: PVM-a.e. invariance, vector norm identity and dominated convergence | Submitted by `tauceti-ai-for-science`; countably generated filters include sequences. |
| [#20931](https://github.com/TauCetiProject/TauCeti/pull/20931) | SA-B43/B45: diagonal and polarized integral comparisons | Submitted by `roed-math`; native scalar vector measures and multiplication pairing. |
| [#21002](https://github.com/TauCetiProject/TauCeti/pull/21002), [#19548](https://github.com/TauCetiProject/TauCeti/pull/19548) | SA-B38 and combined B01: continuous embedding, bounded-Borel algebra and measurable pullback | Continuous compatibility is a supporting contribution to B01; one target is counted once across its contributing PRs. |
| [#21259](https://github.com/TauCetiProject/TauCeti/pull/21259) | SA-D29: self-adjoint C-star norm/spectrum interval equivalence | Submitted by `roed-math`; the printed target explicitly has C-star-algebra scope. |
| [#21490](https://github.com/TauCetiProject/TauCeti/pull/21490) | SSP-D14: Hermitian-dilation spectral transfer | Submitted by `tauceti-ai-for-science`; includes both Gram spaces, multiplicities and the zero block. Supporting for D15, not a D15 perturbation endpoint. |
| [#22089](https://github.com/TauCetiProject/TauCeti/pull/22089) | SA-B83: finite absolute-continuity regularity and variation closure | Submitted by `tauceti-ai-for-science`; native R1-space scope covers compact Hausdorff spaces. |
| [#22522](https://github.com/TauCetiProject/TauCeti/pull/22522), [#22999](https://github.com/TauCetiProject/TauCeti/pull/22999), [#25608](https://github.com/TauCetiProject/TauCeti/pull/25608) | SA-B81/B82/B84: RCLike scalar integration, density comparison and continuous-test uniqueness | Submitted by `tauceti-ai-for-science`; roadmap coverage is separate from proof-descent attribution. |
| [#22879](https://github.com/TauCetiProject/TauCeti/pull/22879) | SA-B58 and compact-metric specialization B02: simultaneous bounded continuous approximation | **Explicit DKPS proof adaptation**, submitted by `tauceti-ai-for-science`; see below. |

PR #22879 integrated at `37cde422ad6a0704abb674630df2025eec56a947`.
`TauCeti/MeasureTheory/Function/ContinuousApproximation.lean` explicitly adapts
the finite-family sum-measure argument from
`ForTauCeti/Analysis/InnerProductSpace/BorelCalculus/Polarization.lean`.
It retains Jon Crall / Claude Opus 5, Kitware 2026, Apache-2.0 attribution.
The accepted APIs are
`MeasureTheory.exists_continuous_norm_le_forall_integral_norm_sub_le` and
`exists_seq_continuous_norm_le_tendsto_integral_norm_sub`: finitely many finite
weakly regular measures on a normal Borel space, a real normed codomain and the
same uniform bound. These cover the compact Hausdorff target and its compact
metric specialization. This adds the explicit descent record to the earlier
pin-compatibility mention; it does not claim a new local retirement.

The recent-issues capture completed with 86 pages, 8,502 unique entries and
78 operator-theory candidates; original PR logins, candidate dispositions,
raw-capture hash and manual findings are saved in the campaign's existing
snapshot/reconciliation paths. A body or title match alone was not promoted to
accepted coverage. In particular #20453 supplies the explicit 5x5 example,
not the whole composite SA-C87 norm/attainment target; SA-B48's exact
simple-symbol norm and the precise D15 specialization remain review boundaries.

Representation PVM [#27902](https://github.com/TauCetiProject/TauCeti/pull/27902)
is open, with claims for SA-B59–62/B79. Its extension principle supplies a route
to multiplicativity without waiting for the separate weighted-measure PR
[#25747](https://github.com/TauCetiProject/TauCeti/pull/25747), also open.
Direct-sum operator-family [#26066](https://github.com/TauCetiProject/TauCeti/pull/26066)
is open as well. Neither open work nor the already accepted linear Borel
operator alone unblocks consumption of B05 → E01 → E35. The five Erotemic PRs
#20359/#26822/#27798/#27799/#27804 remain open. No PR was created, no Lean
source or dependency pin changed, and no Lean build was needed for this
status/provenance refresh.

### 2026-11-04 — two further independent ports prepared

Two branches are compiled and packaged against accepted TauCeti main
`57ab0f657d7fb33d7c9425bf696bec3045b0fd75`; each has that commit as its
parent and neither contains the other branch. They are **prepared, not yet
submitted or integrated**, and do not increase the 699 accepted-target count.
Shared submission material is in `tauceti-dkps-campaign/waves/2026-11-04/`.
The host script imports the bundles, checks exact heads, merge compatibility,
roadmap/API/review evidence and live competing PRs, then pushes and opens PRs.
It reuses the VM validation without any Lake build, cache download or style run.

| Targets | Branch/head | Native module and adapted mathematics |
|---|---|---|
| SA-C84–C85 | `port-sa-c84-c85-spectral-form-bounds`, `1e9b85094c68d3765023e1398c3add79b993c228` | `QuadraticForm/Spectrum.lean`: two global spectral/form inequalities and the native `LowerFormBoundOn`/`UpperFormBoundOn` bridges for an invariant restriction. |
| SA-E14–E21/E23 | `port-sa-e14-e23-yosida-approximants`, `e274c92c0cd53e939842681a6911574ef2c86524` | `LinearPMap/Yosida.lean`: imaginary-shift approximants and symmetric averages, contraction/norm bounds, adjoint symmetry, self-adjointness, commutation and strong convergence on the domain. |

The spectral slice adapts the current
`ForTauCeti/Analysis/InnerProductSpace/SpectralOrder.lean` proofs of
`re_inner_le_of_spectrum_subset_Iic`, `le_re_inner_of_spectrum_subset_Ici`
and the two restriction-to-form bridges. It retains Jon Crall / Claude Opus
4.8 / GPT 5.6 High, Kitware 2026, Apache-2.0. The port uses native real
functional calculus over arbitrary RCLike scalars, operator restriction and
projection completeness, including zero and infinite-dimensional spaces.

The approximation slice adapts
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/YosidaApproximation.lean`
from DKPS donor snapshot `0ddd076af551994fe6bf97c106f600820d7d2283`.
It retains Kitware/Jon Crall/Claude Opus 5 adaptation and explicit Spectra
Formalization Project/Adam Bornemann ancestry at
`8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`, Apache-2.0. The port generalizes
the positive-natural parameter to a signed real shift:
`A_r=-r²R(ir)-irI`, with symmetric average `(A_r+A_{-r})/2`.
Native resolvent/adjoint facts and `ContinuousLinearMap.tendsto_apply_of_dense`
replace duplicated inverse and density proofs. The convergence filter covers
both signs escaping to infinity; compiler-checked examples recover the positive
and negative natural-index sequences. Definitions/algebra need no completeness;
self-adjoint analytic results use complete complex Hilbert spaces. No new group,
Stone theorem or representation PVM is claimed. SA-E22 and E24 onward remain
outside this slice.

Final validation, serial with eight Lean threads: spectral focused build
6,335 jobs, all 13 environment linters on four declarations; approximation
focused build 5,065 jobs, all 13 linters on 17 declarations plus 7 generated.
Both pass full repository header/text style checks (24,399 files) and their
main axiom reports use only `propext`, `Classical.choice`, `Quot.sound`.
The shared packets contain successful final logs, source patches/bundles,
exact-head build evidence and source self-review against all ten rubrics.
Self-review is explicitly distinguished from independent/upstream approval.
VM structural checks leave only the authenticated host live-listing gate
pending; it runs automatically before host submission. Both commits are authored
by `joncrall <erotemic@gmail.com>` with the implementing runtime model trailer.
The local donor proofs, paper consumers and dependency pins are unchanged.


### November 4: complex quarter-angle second review repair

PR [#27804](https://github.com/TauCetiProject/TauCeti/pull/27804) now has pushed
repair `69a234a80fe019a260480174f27536e9e4463df9`, addressing the
[reuse](https://github.com/TauCetiProject/TauCeti/pull/27804#discussion_r4474296512)
and [proof-quality](https://github.com/TauCetiProject/TauCeti/pull/27804#discussion_r4474296809)
findings on `11c98391c9cf41a48679db23875d5437ed41d0cd`.
Native real-part spectral order and reducing-subspace reflection APIs replace
local proof engines. Shared reflection properties, a positive-Lyapunov spectral
estimate, a squared-norm operator estimate and a reflection-spectrum gap criterion
leave the endpoint as assembly. Coercive identities use bundled operator algebra.
The complex endpoint's exact signature and source scope are unchanged; full
real/complex SSP-C31 remains unclaimed. Proof adaptation ancestry recorded above
is preserved; consuming canonical prerequisites is not a new ancestry claim.

Focused warning-as-error compilation passed (6395 jobs), as did all 13 environment
linters (293 declarations plus 242 generated), the standard endpoint axiom
allowlist and full header/text style (23975 files). Shared bundle, cumulative
patch, thirteen-declaration/seven-file body and exact-head evidence are refreshed.
Single-agent source self-review is not upstream approval. The observed PR head
matches this commit; fresh CI/re-review remains pending. GitHub metadata editing
returned 403, so the authenticated host must run
`bash waves/2026-11-03/c31-complex/update-pr-body.sh` from the campaign checkout;
it edits only the description and runs no Lean build. Root dependency pins and
local proofs are unchanged; no integration or donor retirement is claimed.


### November 4: Yosida submission and shared-API review repair

The SA-E14–E21/E23 prefix is submitted as
[#28079](https://github.com/TauCetiProject/TauCeti/pull/28079), observed open.
Pushed repair `293950b684316d94690698d0ae876d66314c1374` addresses the
[reuse](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474721401),
[API](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474722313),
[naming](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474722601),
[documentation](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474722989),
[proof-quality](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474723722)
and [generality](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474770460)
findings on `e274c92c0cd53e939842681a6911574ef2c86524`.
The accepted semigroup Yosida factory, composition identities and commutation
are generalized in place to any nontrivially normed scalar field. The imaginary
factory specializes it at `I*r`; common filter convergence criteria now serve
both real semigroups and imaginary shifts. The conditional factorization is
`LinearPMap.imaginaryYosidaApproximation_apply_eq_smul_resolvent_apply`, with
resolvent membership alone, even for incomplete spaces. Pointwise normalized
convergence is `IsSelfAdjoint.tendsto_smul_resolvent_I_mul_apply`. The two
imaginary-resolvent helpers are in Resolvent; docs and repeated estimates are
repaired. Prior Kitware/DKPS and Spectra/Adam Bornemann ancestry is preserved.

All three modules and real Yosida/Hille-Yosida generation consumers passed the
focused warning-as-error build (5921 jobs). All 13 environment linters passed
(59 declarations plus 20 generated), along with the standard axiom allowlist,
full style (24399 files), signed natural-index limits and expanded scope checks.
The twenty-new/five-generalized API packet and bundle are refreshed in
`tauceti-dkps-campaign/waves/2026-11-04/yosida-approximants`. Source self-review
is not independent/upstream approval; fresh CI/re-review remains pending.
The connector returned 403 for the description update; authenticated host
`update-pr-body.sh` edits metadata without rebuilding. No integration, root pin
change, donor retirement, later Stone result or fresh author-wide PR census is
claimed by this selected repair.


### November 5: consume accepted two-sided exponential decay (#20359)

PR [#20359](https://github.com/TauCetiProject/TauCeti/pull/20359) is integrated
at `85f3eb5579df5ca44ba8cd0921d614b41ab72174`. Fetched non-shallow accepted
main contains that commit with `Source-PR: TauCetiProject/TauCeti#20359` and
`Accepted-Head: 8e0e29ab74e5d5f1e6929951a5f4f6a5f952ed48`. GitHub reports
Bors closure with `merged=false`; acceptance is established by the Git ancestry
and actual source, not by the title or closure flag alone.

The native real theorem is
`TauCeti.exp_neg_mul_abs_isLittleO_abs_rpow_cocompact` in
`TauCeti.Analysis.SpecialFunctions.Pow.Real`: positive real rate, every real
exponent, and the two-sided cocompact real filter. The stronger complex-rate
`TauCeti.cexp_neg_mul_abs_isLittleO_abs_rpow_cocompact` in
`TauCeti.Analysis.SpecialFunctions.Exp.Decay` assumes positive real part.
Both theorem docstrings explicitly adapt historical DKPS
`ForTauCeti/Analysis/Fourier/ExponentialAbs.lean` (source before retirement at
`138bd70b4`; introduced at `f35ffc0`), Jon Crall / GPT 5.6 High, Kitware 2026,
Apache-2.0. This is explicit proof adaptation, not independent implementation
of the same roadmap target.

The dependency pin advances from `5f78b5307b932e1e2ac7848dc7d4fedc6a52d6c1`
to that accepted revision. Mathlib remains
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e`, Lean v4.36.0-rc2.
`RoadmapBridge.CanonicalConsumers` directly checks both exact native signatures.
The old local support file was already retired when Fourier consumers moved to
HaagerupZsido; no duplicate proof, compatibility alias or new donor deletion is
introduced by this landing.

Focused compilation passed (11068 jobs), then the full default build (21677
jobs), then Challenge (19923 jobs), all without warnings. The ext4 bind mount
and installed resource-accounting hook were verified. Durable integration,
source-scope, dependency-review and build evidence is saved in the campaign's
`proof/campaign/reconciliations/2026-11-05-a16.json` and sibling log directory.
The reviewed per-item census now credits SSP-A16 to Erotemic's accepted PR,
with proof adaptation ancestry kept separate from PR authorship.

No new PR is unlocked by A16: every other SSP Part A target already has accepted
coverage in the reviewed ledger, and no remaining source-port task depends on
A16/#20359. The unrelated B16 source-scope mismatch, B12 specification conflict
and representation-PVM dependency remain unchanged. This selected update is not
a fresh semantic audit of all roadmap items or a current author-wide PR count.


### November 5: repair open spectral-form and Yosida submissions

Both PRs remain open and have verified pushed heads; neither is integrated.
[#28078](https://github.com/TauCetiProject/TauCeti/pull/28078) now has
`a75ba39154f072e75eae114891ac0da3e330fe2f`, addressing the
[shared scalar-calculation finding](https://github.com/TauCetiProject/TauCeti/pull/28078#discussion_r4476174300)
on `1e9b85094c68d3765023e1398c3add79b993c228`.
`ContinuousLinearMap.re_inner_algebraMap_apply` lives in QuadraticForm/Bounds,
without completeness, and both spectral inequalities use it. The four original
endpoint signatures are unchanged. The cumulative public API has five new
declarations in two files. Focused compilation (6335 jobs), all 13 environment
linters on 15 declarations, standard axioms and full style (24399 files) passed.
The original SpectralOrder donor authors/license and proof adaptation remain
as recorded above.

[#28079](https://github.com/TauCetiProject/TauCeti/pull/28079) now has
`cf0827228f9b42292a16c972567e35223891be8f`, addressing the current-head
[reuse](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474721401),
[generality](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474770460),
[documentation](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474722989)
and [proof-quality](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4474723722)
findings on `293950b684316d94690698d0ae876d66314c1374`.
The existing `TauCeti.Semigroups.norm_yosidaApproximation_le` now works over any
nontrivially normed field, from `‖λ‖ * ‖R(λ)‖ ≤ 1`, with conclusion
`‖A_λ‖ ≤ 2 * ‖λ‖` and no positivity hypothesis. The imaginary specialization
uses this shared bound. The unused specialized factorization wrapper is removed;
the generic composition theorem supplies it. Symmetric convergence states the
averaging identity explicitly, and the module lists the general convergence
criteria alongside their real atTop specializations. Cumulative API: nineteen
new and six generalized declarations in three files. Focused/real-generation
regression compilation (5921 jobs), all 13 linters (58 declarations plus 19
generated), standard axioms, expanded scope examples and full style (24399 files)
passed. Kitware/DKPS and Spectra ancestry is preserved.

Exact-head bundles, cumulative patches, validation and single-agent source
self-review are refreshed under campaign `waves/2026-11-04/`. Actual review
comments retain their reviewed commits; source self-review is not independent or
upstream approval. Fresh CI/re-review remains pending. GitHub description edits
returned connector 403; authenticated host
`bash waves/2026-11-04/update-pr-bodies.sh` updates both descriptions and performs
no Lean build. Campaign tasks now record these as submitted open PRs instead of
prepared-only branches. Root pins and local donors are unchanged in this repair.


### November 5: lower-level home for shared Yosida theory (#28079)

Placement repair `25ff5e8155bd88e514049bd77eea0ad1477a3e3c` is pushed to
[#28079](https://github.com/TauCetiProject/TauCeti/pull/28079), addressing
[the placement finding](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4476646340)
on `cf0827228f9b42292a16c972567e35223891be8f`.
The shared definition and eight supporting theorems now live in
`TauCeti.Analysis.Normed.Operator.LinearPMap.Yosida`, in the root `LinearPMap`
namespace. Both self-adjoint approximations and real semigroup generation
consume that module. The old `TauCeti.Semigroups` declarations are deleted;
no compatibility aliases or forwarding module remain. All real consumers
are migrated, and theorem hypotheses/conclusions are preserved.

The shared module has three TauCeti modules in its source import closure;
the self-adjoint consumer has twelve. Neither closure contains a TauCeti
semigroup module. Focused and real-generation regression compilation passed
(5923 jobs). All 13 environment linters passed across ten changed modules
(121 declarations plus 38 generated), along with scope examples, standard
axioms and full style (24400 files). Formal source notices and mathematical
references remain intact; earlier DKPS/Spectra ancestry is unchanged.

The exact-head campaign bundle, cumulative patch, description and validation
are refreshed. GitHub confirms the new head and open state; fresh upstream
CI/review remains pending. Description editing returned connector 403, so the
authenticated host must run the packet's `update-pr-body.sh`, which performs
no Lean build. This is an unmerged PR repair, not integration: root dependency
pins and retained donor proofs remain unchanged.


### November 5: current review repairs for #27804, #28078 and #28079

All three remain open, with verified pushed heads and no new integration claim.
For [#27804](https://github.com/TauCetiProject/TauCeti/pull/27804), repair
`9efbcd31f26c3e8064828a2e8b9202b81f99aa9c` addresses the
[reuse](https://github.com/TauCetiProject/TauCeti/pull/27804#discussion_r4474296512)
and [proof-quality](https://github.com/TauCetiProject/TauCeti/pull/27804#discussion_r4474296809)
findings on `69a234a80fe019a260480174f27536e9e4463df9`. Form hypotheses now use
canonical LowerFormBoundOn/UpperFormBoundOn; positivity uses the native bound
consequence. Reflection and Lyapunov algebra uniformly use multiplication and
identity. The two reflection comp names are replaced by
`reflection_mul_eq_neg_mul_of_maps_orthogonal` and
`reflection_mul_add_mul_reflection`, without aliases.
`ContinuousLinearMap.re_inner_star_apply_self` belongs to Adjoint;
`conj_add_star_of_lyapunov` belongs to Coercive. Shared bounded-reflection
component evaluations and native orthogonal decomposition eliminate repeated
coercion/decomposition work. The reflection polynomial uses coe_reflection and
projection idempotence, and the norm-square step uses Mathlib's adjoint identity.
Proof comments mark the centering, positive-weight, Lyapunov and spectral stages.
The external scope example recovers the original raw-inequality endpoint:
mathematical complex Hilbert scope is preserved, while hypothesis presentation
changes to the canonical predicates. Focused compilation (6399 jobs), all 13
linters on eight modules (147 declarations plus 123 generated), standard axioms,
scope example and full style (23975 files) passed. Cumulative API: seventeen
declarations in eight files. Existing DKPS/paper and independent dependency
attribution remains intact; the real C31 branch is not claimed.

For [#28078](https://github.com/TauCetiProject/TauCeti/pull/28078), repair
`a12afe9ecfa8aeadc942701c5820cb5807cc5d9e` addresses
[restriction transport](https://github.com/TauCetiProject/TauCeti/pull/28078#discussion_r4476174300)
on `a75ba39154f072e75eae114891ac0da3e330fe2f`: both bridges explicitly use the
restriction-application, subspace-inner-product, norm and subtype transport
lemmas. The four public signatures are unchanged. Focused compilation (6335
jobs), all 13 environment linters (15 declarations), standard axioms and full
style (24399 files) passed.

For [#28079](https://github.com/TauCetiProject/TauCeti/pull/28079), repair
`24d3137c101232863e9bb4c568f0b18aff8f8e9c` addresses the
[redundant import](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4481580259)
and [module-boundary documentation](https://github.com/TauCetiProject/TauCeti/pull/28079#discussion_r4481672625)
on `25ff5e8155bd88e514049bd77eea0ad1477a3e3c`. The semigroup consumer removes
its direct Dense import and describes only its own real-parameter results in
Main results, linking imported generic theory to its lower-level home. The
mathematical API is unchanged. Focused/real-generation regression compilation
(5923 jobs), all 13 linters (121 declarations plus 38 generated), scope examples,
standard axioms and full style (24400 files) passed.

Each shared packet has a current-head bundle, cumulative patch, description,
validation and source self-review. Combined commit-status reads returned no
contexts on the new heads; fresh upstream CI/review is pending. Actual review
comments retain the commits they assessed; local source self-review is not
independent approval. Metadata edits returned connector 403. The authenticated
host can run `bash waves/2026-11-04/update-pr-bodies.sh` from the campaign
checkout to synchronize all three descriptions; it verifies heads and runs no
Lean commands. Root pins and retained donors are unchanged by these repairs.

### Accepted Ritz tangent and Yu–Wang–Samworth alignment (2026-11-05)

The Tau Ceti pin advances to `95f09254dec44b756e90d78f20f93dc4d3572783`,
with Mathlib `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` and Lean
`v4.36.0-rc2` unchanged. Main contains the following directly submitted
integrations, verified by their Source-PR and Accepted-Head trailers:

- [#26822](https://github.com/TauCetiProject/TauCeti/pull/26822), integration
  `3dd25fa214`, accepted head `eb2a55583073cd896eaff219dc98ffa80254999c`:
  the canonical finite-dimensional Ritz tangent inequality and gap exclusion,
  adapted from `DavisKahan/FiniteDimensional/TanTheta/RitzResidual.lean`
  (Jon Crall / GPT 5.6 High, Kitware 2026, Apache-2.0). Its native Galerkin
  orthogonality replaces the local duplicate. The projected Sylvester identity,
  strict singular-value bound and left-singular-vector adjoint identity also
  replace their local copies with the accepted native declarations. The native endpoint acts on the
  subspace carrier and canonical tangent map; the local paper theorem and Ky Fan
  prefix inequality retain arbitrary trial coordinates and tangent representatives.
- [#27798](https://github.com/TauCetiProject/TauCeti/pull/27798), integration
  `7391268dbb`, accepted head `ce5bce7a364740837552d94e7c34a50cba0518e1`:
  ordered eigenframe alignment, adapted from the paper-facing local theorem
  (Jon Crall / GPT 5.6 High, Kitware 2026, Apache-2.0). Its independent
  Procrustes dependency is not attributed to DKPS. The paper wrapper retains
  its two-frame conclusion and applies the stronger fixed-population-frame API.
- [#27799](https://github.com/TauCetiProject/TauCeti/pull/27799), integration
  `8095072f93`, accepted head `46fb9c359d6b5b7d6c7dea1ff1bb6c1b27a02b99`:
  phase-aligned single-eigenvector bound, adapted from the corresponding local
  paper theorem with the same source attribution. The paper wrapper applies it
  directly; real sign and rectangular downstream conclusions remain in place.

Bors integrates these PRs via commits even though GitHub reports them closed
without a conventional merge flag. This integration evidence supersedes the
older open/CI observations above; those observations describe earlier heads.

Validation: affected tangent, residual and YWS consumers passed their focused
build; the final default `lake build` passed 21,727 jobs, and `lake build
Challenge` passed 19,947 jobs. No warnings were reported. Both builds used the
VM-local ext4 cache and eight Lean threads.

### #27804 merge conflict resolved (2026-11-05)

[#27804](https://github.com/TauCetiProject/TauCeti/pull/27804) merge commit
`c13e4ecdc9b0551d4eeff84bcb9b9e44d970df0f` incorporates accepted main
`238c3872f4b9be432bb6c5bbb1a0cf1e3675af66`. The conflict in
`ContinuousFunctionalCalculus.lean` was resolved by retaining both main's
real-rpow results and the PR's complex half-plane lemma. The PR remains open;
GitHub reports it mergeable. Focused build (6427 jobs), all 13 environment
linters, the scope example and full style (26286 files) passed. Upstream CI and
review on the merge head remain pending. The shared campaign packet contains
the updated branch bundle and a host command for synchronizing its description.

### #28079 domain convergence and imaginary-shift review (2026-11-05)

[#28079](https://github.com/TauCetiProject/TauCeti/pull/28079) repair
`725864e54f56217421a7ee2bfa5742e322d9ca34` exports the equality between the
imaginary-shift and generic Yosida approximations. It extracts scalar- and
filter-general domain convergence without density or uniform normalized-resolvent
bounds, reuses that theorem in the dense convergence result, and removes the
unused real-only domain convergence proof. The focused build and real generation
regression (5923 jobs), all 13 environment linters, external scope examples, and
full style (24400 files) passed. The PR remains open; upstream CI/review on the
new head is pending. The shared packet contains the updated branch and description.

### #28079 normed-space review repair (2026-11-05)

[#28079](https://github.com/TauCetiProject/TauCeti/pull/28079) repair
`669b77958c667f9e79d86299865b53e3ace10f89` exports the symmetric approximation's
resolvent formula and generalizes the imaginary and symmetric algebraic
constructions to complex normed spaces. Self-adjoint results retain their
complete Hilbert-space hypotheses. Focused build and semigroup regression (5923
jobs), normed-space examples, all 13 environment linters and full style passed.
The PR remains open and mergeable; fresh upstream CI/review is pending.

### Representation PVM and Cayley construction candidate (2026-11-05)

Independent [#27902](https://github.com/TauCetiProject/TauCeti/pull/27902) is
accepted in `e87c14a158d920aa4da5e0340f690cb052506152`, already contained in
DKPS's Tau Ceti pin. Its representation PVM and integral apply to `cfcHom`
directly; separate SA-B05/B30 forwarding facades would duplicate that accepted
API. Its item-level attribution is reconciled below.

The construction portion of SA-E01 is prepared on fork branch
`port-sa-e01-cayley-spectral-pvm`, commit
`2f582c0f01d06288b8401ced61f6ec030ed6ba34`, based on accepted Tau Ceti main
`be6518de91d3cd0f039f0011b6b12f84690b0b62`. It adapts the DKPS Cayley
coordinate and spectral-PVM construction (Jon Crall / Claude Opus 5, Kitware,
Apache-2.0), using the independent accepted representation PVM and measurable
map rather than duplicating the old local bounded calculus. It does not prove
SA-E02 nullity or later resolvent statements. Focused compilation (6515 jobs),
13 environment linters, scope examples and full style passed. The packet requires
independent review and live host preflight before any PR; no PR, acceptance or
local donor retirement is claimed.

### Selected roadmap-to-PR reconciliation (2026-11-05)

The following integrations are present in the Tau Ceti pin
`95f09254dec44b756e90d78f20f93dc4d3572783`. The first three were submitted
by Erotemic and adapted from this repository; their source attribution and
local consumption are recorded in the accepted Ritz/Yu–Wang–Samworth section
above. These are roadmap targets, not additional claims about theorem ancestry.

| Roadmap target | Accepted PR | Result |
| --- | --- | --- |
| SSP-C28, SSP-C29 | [#26822](https://github.com/TauCetiProject/TauCeti/pull/26822) | Ritz-residual tangent bound and exclusion of the right-angle pole, without a rank comparison. |
| SSP-D17 | [#27798](https://github.com/TauCetiProject/TauCeti/pull/27798) | Population-gap aligned eigenframe bound, with the population frame fixed. |
| SSP-D18 | [#27799](https://github.com/TauCetiProject/TauCeti/pull/27799) | Population-gap single-eigenvector bound with a sign or phase. |

The following accepted work was submitted by `tauceti-ai-for-science`. It
advances the same operator-theory roadmap and is tracked even where the proof
was not adapted from DKPS:

| Roadmap target | Accepted PR | Result and provenance |
| --- | --- | --- |
| SA-B60–B62, SA-B79 | [#27902](https://github.com/TauCetiProject/TauCeti/pull/27902) | Representation-PVM regularity, recovery, uniqueness and commutant comparison. The PR describes an independently written representation construction and consumes earlier accepted foundations; that does not establish independent ancestry for every dependency. |
| SA-B64 | [#25747](https://github.com/TauCetiProject/TauCeti/pull/25747) | Weighted scalar-measure and change-of-density calculus. No DKPS proof adaptation is asserted. |
| SA-B80 | [#26066](https://github.com/TauCetiProject/TauCeti/pull/26066) | Hilbert direct-sum operator laws, building on Mathlib's `lp.mapCLM`. No DKPS proof adaptation is asserted. |

[#27902](https://github.com/TauCetiProject/TauCeti/pull/27902) also supplies
the representation PVM and an integrated weighted matrix-element identity for
SA-B59. The roadmap additionally specifies a measure-level `withDensity`
identity; its exact accepted declaration has not been identified, so this
ledger records #27902 as supporting SA-B59 rather than asserting full coverage.
The campaign's item-level ledger records the integration commits and the
distinction between submitter and proof descent. Its earlier complete inventory
has not been re-audited in full as part of this selected reconciliation.

### Cayley spectral measure review repair (2026-11-06)

The SA-E01 construction is open as
[#29129](https://github.com/TauCetiProject/TauCeti/pull/29129), not yet
accepted. Review repair `9ad5b5edcde213e1577fad7f864cafcb89075fc0` proves
that the inverse coordinate recovers a real parameter, names the partial-map
measure `IsSelfAdjoint.cayleySpectralPVM`, and leaves the projection and
diagonal formulas as explicit rewrite lemmas. The focused build, 13
environment linters, scope example and full style checks passed. Fresh upstream
CI and review remain pending. The campaign packet has the updated PR description;
the GitHub app could not edit it, so its host update script remains to be run.

### Quarter-angle reflection reuse repair (2026-11-06)

[#27804](https://github.com/TauCetiProject/TauCeti/pull/27804) had a
successful upstream build but remained awaiting author due to review findings.
Commit `8ad2edaeb9f74575475138f7b67e8289d00450b0` removes two duplicate
reflection-evaluation wrappers and applies Mathlib's existing lemmas directly.
The focused quarter-angle build, 13 environment linters, scope example and full
style check passed. The PR remains open; fresh upstream CI and review are pending.
The GitHub app could not edit its description; the campaign packet contains the
corrected body and a host update script.

### Spectral restriction and Yosida integrations (2026-11-06)

Tau Ceti pin `a67a65006c07449dcb2ebe1a3a8b6bf6e0b909f8` contains both
directly submitted, DKPS-adapted integrations. Mathlib remains at
`1b1ccf4b088b32fa3f23f2de1127433254a81e1e` and Lean at `v4.36.0-rc2`.

- [#28078](https://github.com/TauCetiProject/TauCeti/pull/28078), roadmap
  SA-C84/C85, integrated as `f51ebb785dd4b3421cbd1442884fba30d5775364`
  from accepted head `e841af4a6ea1187f79edbac56ec9256c6d02d061`. Its
  spectral inequalities and restriction form bounds adapt
  `ForTauCeti/Analysis/InnerProductSpace/SpectralOrder.lean` (Jon Crall,
  Claude Opus 4.8 and GPT 5.6 High; Kitware, Apache-2.0). Local consumers use
  those native declarations directly. The separate global form-bound packaging
  and projector-distance theorem remain local.
- [#28079](https://github.com/TauCetiProject/TauCeti/pull/28079), roadmap
  SA-E14–E21 and SA-E23, integrated as
  `958ea898407ffa3925584ae4cf2a58517097f911` from accepted head
  `669b77958c667f9e79d86299865b53e3ace10f89`. Its signed-real Yosida
  approximation and convergence generalize the local positive-natural-index
  development (Jon Crall and Claude Opus 5; Kitware, Apache-2.0), which itself
  adapted Spectra's `YosidaHille/Approximation/{Helpers,Defs}.lean` (Adam
  Bornemann, Spectra Formalization Project, Apache-2.0). Local consumers now
  use the native approximation, self-adjointness, commutation and convergence;
  the downstream exponential-flow and Stone arguments remain local.

Both integrations are verified from their `Source-PR` and `Accepted-Head`
trailers and ancestry in the pinned revision. Bors reports these PRs closed
without GitHub's conventional merged flag.

Validation: focused spectral-order and Yosida/Stone consumers passed, followed
by the full default `lake build` (21,739 jobs) and `lake build Challenge`
(19,959 jobs), without warnings. The newer pin also required an explicit
operator-ideal modulus import at the shared approximation-number boundary;
the affected unbounded Sylvester and double-angle consumers passed focused
builds. Builds ran serially using the VM-local cache.

### Prepared Yosida flow submissions (2026-11-06)

Two independent branches based on accepted Tau Ceti main
`a67a65006c07449dcb2ebe1a3a8b6bf6e0b909f8` are pushed, but no PR or
integration is yet claimed:

- SA-E22: `port-sa-e22-yosida-flow`, head
  `7da4f883bfe38be6ab012e1263536b8b446b6e49`, constructs the native
  strongly continuous unitary group of each symmetric approximant.
- SA-E24: `port-sa-e24-yosida-uniform`, head
  `132a3678a2e7f9ddc9f199b8c6108c5091c77c5c`, proves uniform Cauchy
  convergence on bounded time intervals; it does not import SA-E22.

Both adapt DKPS proofs with the Spectra ancestry recorded in their source and
submission packets. Focused warning-as-error builds, 13 environment linters,
scope examples and full style passed. The compact-time result strengthens the
donor's pointwise Cauchy theorem. Submit the two packets with
`tauceti-dkps-campaign/waves/2026-11-06/submit.sh --submit` on the authenticated
host; the script runs no Lake command. SA-E25–E27 and SA-E29 are not claimed.

The submissions are now open as
[#30735](https://github.com/TauCetiProject/TauCeti/pull/30735) and
[#30736](https://github.com/TauCetiProject/TauCeti/pull/30736). Their respective
repair heads `b4e098d53b171d60b9c32097ce0151ad2cc26d5e` and
`b8df55ccd4af8b5aea1b0df69f8d6e2265028127` independently move the existing
upstream `Yosida.lean` to `Yosida/Basic.lean` and place each new module in that
directory. Focused builds, all 13 environment linters, scope examples and full
style checks passed for each head. These are open PRs, not integrations; fresh
upstream CI and review remain pending.

Review follow-ups on the same open PRs: #30735 head
`f7bfa4287601944a9b143d646931ee8bfccc81e1` uses Tau Ceti's native bounded
Stone group instead of reimplementing its group laws and unitarity. #30736
head `a534eff23c536fc0a1571e1e9c42dda9178696b1` uses the native uniform-Cauchy
density theorem, places reusable bounded exponential estimates in their own
inner-product-space module, and records the direct DKPS and Spectra ancestry.
Both focused builds, 13 environment linters, scope checks and full style passed.
Fresh upstream CI and review remain pending. The GitHub app rejected the PR
description edits; the campaign's `waves/2026-11-06/update-pr-bodies.sh`
updates the prepared descriptions on the authenticated host without a build.

### Spectral measure review and Yosida roadmap overlap (2026-11-08)

[#29129](https://github.com/TauCetiProject/TauCeti/pull/29129) remains open at
`f54ce71aba58bdca2a7ca5cf791ed59dc714ef53`: the Cayley spectral measure is
named `IsSelfAdjoint.spectralPVM`, its coordinate is registered as measurable,
and a unit-circle right-inverse theorem is proved. Its focused build and 13
linters passed. This is a submission, not an upstream integration.

[#30735](https://github.com/TauCetiProject/TauCeti/pull/30735) remains open,
but its current review finds all three proposed declarations redundant. A
Lean example using accepted `StronglyContinuousGroup.ofBoundedExp`,
`isUnitary_ofBoundedExp`, and `isSelfAdjoint_symmetricYosidaApproximation`
proves the SA-E22 unitary-group assertion directly, without the PR's wrappers.
The user authorized closing the PR as already covered. The connected GitHub
app rejected the close request (403), so authenticated host closure is pending.
This observation does not attribute the native bounded-group implementation to DKPS.


### November 9: consume native bounded Yosida flows

At the unchanged accepted Tau Ceti pin
`a67a65006c07449dcb2ebe1a3a8b6bf6e0b909f8`, every bounded approximating
flow now directly uses
`StronglyContinuousGroup.ofBoundedExp (A.symmetricYosidaApproximation (n : ℝ))`.
This consumes the existing coverage of SA-E22 that motivated the authorized
covered disposition of [#30735](https://github.com/TauCetiProject/TauCeti/pull/30735).
GitHub verification on November 9 confirms #30735 is closed and unmerged;
[#30736](https://github.com/TauCetiProject/TauCeti/pull/30736) remains open
and unmerged. This is a local integration of accepted APIs, not a claim that
#30735 merged or that the native bounded-group proofs descended from DKPS.

The retired local declarations are `yosidaApproximantSymSA`, `expApprox`,
`expApprox_zero`, `expApprox_add`, `inner_expApprox`, `expApprox_eq_expTime`, and
`norm_expApprox`. Their callers use native zero/addition laws,
`isUnitary_ofBoundedExp`, `IsUnitary.norm_map`, `IsUnitary.inner_map_map`, and
`IsUnitary.map_smul` directly. No bounded Yosida-flow adapter or re-export
replaces them. `continuous_expApprox_apply` is also retired in favor of native
`continuous_orbit`.

The remaining mathematics has the following current names:

| Historical DKPS declaration | Current declaration and scope |
| --- | --- |
| `norm_expApprox_sub_le` | `LinearPMap.norm_yosidaFlow_sub_le`, commuting Duhamel bound for the two native approximating groups |
| `norm_expApprox_sub_self_le` | `LinearPMap.norm_yosidaFlow_sub_self_le`, the domain continuity bound |
| `cauchySeq_expApprox_of_mem_domain` / `cauchySeq_expApprox` | `LinearPMap.cauchySeq_yosidaFlow_of_mem_domain` / `cauchySeq_yosidaFlow`, pointwise Cauchy convergence |
| `integral_expApprox` | `LinearPMap.integral_yosidaFlow`, native bounded-flow integral identity; the unused self-adjointness parameter is removed |
| `specProjection_comm_expApprox` | `LinearPMap.specProjection_comm_yosidaFlow`, pointwise commutation of the spectral projection with the native bounded flow |

All original complete complex Hilbert-space scopes are preserved, including
zero-dimensional and nonseparable spaces. The Duhamel support now consumes
native bounded Stone unitarity instead of maintaining an adjoint/norm proof
engine. Its unused `IsSkewAdjointCLM`, `isSkewAdjointCLM_I_smul`,
`commute_expTime`, and `real_smul_I_smul` declarations are retired. The
commuting Duhamel estimate and the pointwise strong-limit construction remain
local mathematics; neither is labeled an accepted upstream theorem by this
change. The separate legacy unbounded unitary-group carrier and its Stone
proofs remain to be migrated to the native group/generator representation.

Historical source anchors are DKPS `303682284`,
`ForTauCeti/Analysis/InnerProductSpace/LinearPMap/YosidaApproximation.lean`,
`StoneUniqueness.lean`, `SpectralProjectionGroup.lean`, and
`ForTauCeti/Analysis/InnerProductSpace/SkewAdjointExponential.lean`.
Copyright 2026 Kitware, Jon Crall/Claude Opus 5, Apache-2.0; the Yosida and
Duhamel donors preserve Spectra Formalization Project/Adam Bornemann ancestry
at `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`. The native API source anchors
are `TauCeti/Analysis/Semigroups/Group/{Basic,Unitary,Stone/Basic}.lean` at the
accepted pin above. Existing provenance notices are retained.

Validation for this slice: focused Yosida/Stone/projection consumers passed,
followed serially by the full default `lake build` (21773 jobs) and
`lake build Challenge` (19999 jobs), with no warnings. Final logs are
`.lake/migration/yosida-focused.log`, `full.log`, and `challenge.log`.
The static declaration-name checker reports 41 unrelated existing findings;
its baseline is retained for comparison during the native-carrier migration.


### November 9: retire the parallel unitary-group and generator stack

The maintained Yosida and Hilbert–Schmidt Sylvester constructions now produce
native `TauCeti.Semigroups.StronglyContinuousGroup` objects with the native
`IsUnitary` property. All consumers use their native `stoneGenerator`, whose
normalization is `-i` times `complexGenerator`; the corresponding real orbit
derivative is `i` times the Stone generator. The separate
`TauCeti.OneParameterUnitaryGroup` record, generator-domain construction,
chosen-limit generator, semigroup bridge, and forward Stone proof are deleted.
No replacement group or generator record is introduced.

The accepted integration is
[`69f07fb7230ae5b6f99b87ac83c898043bc903c7`](https://github.com/TauCetiProject/TauCeti/commit/69f07fb7230ae5b6f99b87ac83c898043bc903c7),
which is verified to be an ancestor of the unchanged Tau Ceti pin
`a67a65006c07449dcb2ebe1a3a8b6bf6e0b909f8`.
[#13869](https://github.com/TauCetiProject/TauCeti/pull/13869) was submitted
directly by Erotemic. Its fresh Bors success notice and accepted-main
integration establish acceptance; GitHub's `merged = false` flag is not used
to deny that integration, and its closed state alone is not used as evidence.

| Retired DKPS module | Native mathematics consumed | Roadmap and provenance |
| --- | --- | --- |
| `OneParameterUnitaryGroup/Basic.lean` | `StronglyContinuousGroup`, `stoneGenerator`, its domain/application formulas, reflection and native orbit differentiation; `LinearPMap.isSelfAdjoint_of_surjective_addSub` | SA-A21/A22: #13869 explicitly adapts the DKPS normalization and shifted-surjectivity criteria; this does not attribute the entire pre-existing native group framework to DKPS |
| `OneParameterUnitaryGroup/SemigroupBridge.lean` | native `toSemigroup`, group/semigroup generator identification and `complexGenerator_restrictScalars` | #13869's generator source explicitly credits the DKPS bridge for delegation to the forward semigroup |
| `OneParameterUnitaryGroup/Stone.lean` | native `isSelfAdjoint_stoneGenerator`; native `LinearPMap.dense_domain_of_surjective_add_I` | SA-A21/A22: native `Group/Unitary.lean` and `LinearPMap/SelfAdjoint.lean` disclose the DKPS adaptation |
| `OneParameterUnitaryGroup/Commutant.lean` | native `IsUnitary.complexGenerator_commute`, normalized by `-i` for Stone consumers | SA-A13/A14: #13869 explicitly adapts the DKPS bounded-commutant argument and generalizes it through complex-linear semigroups |

The spectral restriction now applies the accepted shifted-surjectivity
criterion directly; it no longer imports the legacy group layer or supplies
a redundant separate density hypothesis. The native joint-continuity theorem
`tendsto_apply` also replaces the local Sylvester `tendsto_U_apply` proof.

`ForTauCeti/Analysis/Semigroups/Group/ComplexOperator.lean` is the remaining
small donor bridge. It packages native complex linearity as a complex
continuous linear map for operator composition/adjoints, and derives the
Stone-normalized two-sided quotient and commutant properties from native
orbit differentiation and complex-generator commutation. It defines neither
a group carrier nor a generator/domain. Its complex-adjoint identity retains
the old DKPS/Spectra ancestry; the other bridges are direct applications of
native APIs, not copied generator constructions. These bridge declarations
are not claimed to be accepted upstream.

The concrete Yosida-limit recovery is now
`TauCeti.LinearPMap.stoneGenerator_genToGroup`, with supporting
`tendsto_stoneDiffQuot_genToGroup`. The Hilbert–Schmidt identification remains
`generator_sylvesterGroup_apply`, now stated directly with native Stone
generators, and its negative-time helper is
`tendsto_stoneDiffQuot_neg_time`. Its conclusion is still the domain-aware
self-adjoint Sylvester equation `K Z = A Z - Z B`; no factor of `i`, sign,
or domain hypothesis is silently changed. The source-facing consumers and
explicit axiom audit are migrated in the same slice.

All original complete complex Hilbert-space scopes are preserved, including
zero spaces, nonseparable spaces and independent source/target universes.
The `lp` group uses the real scalar structure obtained from its complex
Hilbert space, matching the native unitary-group API. The pointwise Yosida
convergence, explicit limit, and their integral/generator recovery remain
local; abstract native Stone existence does not by itself identify that
particular approximating sequence. Open #30736 is not counted as integrated.

Historical source anchors before retirement: DKPS `7327e26f4`, the four
`ForTauCeti/Analysis/InnerProductSpace/OneParameterUnitaryGroup/` modules.
Kitware 2026, Jon Crall/Claude Opus 5, Apache-2.0; preserve the Basic module's
Spectra Formalization Project/Adam Bornemann ancestry at
`8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`. The new bridge credits those
notices and OpenAI gpt-6.1-sol for the current native reductions. Native
source provenance is in `Group/{Generator,Unitary}.lean` and
`InnerProductSpace/LinearPMap/SelfAdjoint.lean` at the accepted pin above.


Final validation: focused native-generator/Sylvester consumers passed (6700
jobs), followed by spectral-gap, paper, roadmap and explicit axiom-audit
consumers (7484 jobs). The final bridge build passed (5906 jobs). The full
default `lake build` passed (21767 jobs), then serially `lake build Challenge`
passed (19993 jobs), with no warnings. Logs are local under
`.lake/migration/native-{groups-focused,consumers-focused,bridge-final,full,challenge}.log`.
Retired-module build products were removed before the final full build.
The static name-drift check has exactly the same 41 findings as its saved
pre-migration baseline, with no added finding. The repository cache remains
bind-mounted on VM-local ext4; dependency pins are unchanged.


### November 16: repair pending SA-E01 and SA-E24 submissions

Both directly submitted PRs remain open and unmerged: [#29129](https://github.com/TauCetiProject/TauCeti/pull/29129)
(SA-E01, Cayley spectral-PVM construction) and [#30736](https://github.com/TauCetiProject/TauCeti/pull/30736)
(SA-E24, compact-time uniform Cauchy convergence of symmetric Yosida orbits).
Neither is counted as an accepted integration. Repaired heads
`b2079662d849812b32c84672602dd3f023923d23` (#29129) and
`292a7d472a646809988c8f5fe5ce214dc0eb2eb9` (#30736) are pushed;
live GitHub metadata confirms both branches are mergeable.

The local `SkewAdjointExponential.norm_expTime_sub_expTime_le` now consumes
native `TauCeti.exp_add_sub_exp_eq_integral` at the unchanged accepted pin
`a67a65006c07449dcb2ebe1a3a8b6bf6e0b909f8`. Evaluation at a vector,
commutation of the generator difference and native unitarity give the original
bound for every real time, on arbitrary complete complex Hilbert spaces.
The duplicate interpolation/FTC proof is removed, together with unused
`commute_expTime_of_commute` and private `hasDerivAt_expTime_sub`.
The derivative helpers actually used by the Stone/Yosida integral argument remain.
The identical reduction repairs #30736's reuse finding. This is consumption
of an accepted identity, not a claim that the submitted Duhamel estimate has
landed. Historical Spectra/Adam Bornemann and Kitware/Jon Crall/Claude Opus 5
Apache-2.0 notices remain; the current native reduction is by OpenAI gpt-6.1-sol.

#29129 restores simp rules only for the projection and diagonal observations,
while leaving `spectralPVM_def` an explicit rewrite. The current API-design
request conflicts with an earlier request to remove those same attributes;
the campaign packet records both review links and prepares a reply requesting
reassessment. Reviewer agreement is not claimed. Repair sources and validation
are preserved in `tauceti-dkps-campaign/waves/2026-11-16/`.


Validation for the November 16 donor reduction: focused exponential, Yosida
and Stone-uniqueness consumers passed (5952 jobs); the full default build
passed (21779 jobs), followed serially by Challenge (20001 jobs), without
warnings. Logs are `.lake/pr-repairs-2026-11-16/donor-{focused,full,challenge}.log`;
compressed copies are preserved in the shared campaign repair packet.
Dependency pins are unchanged; the root `.lake` remains bind-mounted on ext4.


### November 16: accepted-main operator roadmap and proof-lineage audit

Audit inputs: DKPS `6b4cbc21d` with unchanged Tau Ceti dependency
`a67a65006c07449dcb2ebe1a3a8b6bf6e0b909f8`; the user's parallel Tau Ceti
main is `086028a6d8d186715b52fac7f3e7b23175ed2dc9` (37465 reachable commits,
10562 after the dependency pin). The nine scoped roadmap README blobs at local
roadmap `fe5400174e8f9e8ce96423e5122b6dc4c5acf632` are identical to reviewed
`a0ad405e151ff6e42b3c5e372ac3f24e168ad68f`; no roadmap was edited.

Discovery inspected commit bodies with explicit operator-roadmap/target mentions,
core operator/PVM/partial-map/ideal/Hardy path history, and all changed Lean files
with DKPS/Kitware/Spectra attribution. Selected PR bodies and original GitHub
logins were fetched live. Accepted integrations below were verified as ancestors
of the supplied main, with Source-PR/Accepted-Head trailers where present.
A closed PR alone is not merge evidence. The shared campaign retains the
42 selected PR records, exact integration commits, accepted heads, changed paths,
source bodies and scope decisions at campaign commit
`9bb6092142483886a4b94b553ab1501a81e2b3f2`, in
`proof/campaign/reconciliations/2026-11-16-operator-integrations.json`.
This is not a fresh exhaustive live PR inventory or an audit of all 899 targets.

**Attribution boundary:** these roadmaps and local source developments document
DKPS's contribution to the program of work. A roadmap item being implemented
by someone else is recorded as such even when no DKPS proof descent is known.
That does not establish that the contributor saw, copied or independently
reinvented our exact proof. Original upstream PR authorship, local prior
mathematics, explicit proof adaptation, transitive dependency use and unknown
descent are recorded separately.

| Accepted PR / target | Upstream submitter | Relationship to DKPS and consumption status |
| --- | --- | --- |
| [#27804](https://github.com/TauCetiProject/TauCeti/pull/27804), SSP-C31 complex branch | Erotemic | Explicit adaptation of the full DKPS Lyapunov/similarity/CFC argument; available on new main, not yet consumed at the DKPS pin. The real branch remains separate. |
| [#38148](https://github.com/TauCetiProject/TauCeti/pull/38148), SSP-B17/B19 | tauceti-ai-for-science | New complex, domain-aware Rosenblum uniqueness and total-operator specialization. Uses the accepted DKPS-derived Sylvester interface; direct descent of its Cayley/CFC proof is not established. Quantitative SSP-B16 is not proved by uniqueness. |
| [#37810](https://github.com/TauCetiProject/TauCeti/pull/37810), SSP-D15 | tauceti-ai-for-science | Exact finite RCLike dilation pairwise-gap bound; consumes accepted dilation and pairwise sine infrastructure, including DKPS-derived prerequisites. No direct adaptation claim for this new proof. Supersedes the former supporting-only D15 disposition. |
| [#41373](https://github.com/TauCetiProject/TauCeti/pull/41373), OI-A37 | roed-math | Explicit closed-unit-ball tail/min-max statements on main; local `MinMax.lean` already proves a related real/subtype projection version. No DKPS descent established. Mathlib still owns the underlying whole-space closed-ball norm fact. |
| [#29798](https://github.com/TauCetiProject/TauCeti/pull/29798), SA-B70 | mm3141-bot | Unitary transport of arbitrary compact-space representation PVMs/integrals, including different Hilbert spaces. Local normal-operator naturality is related but does not certify the full general representation theorem; no proof descent established. |
| [#36869](https://github.com/TauCetiProject/TauCeti/pull/36869) | harahu | Explicit descendant of our accepted #13871: double graph adjoint equals closure, adjoint domain dense for closable operators without domain-density assumption. Kitware/Jon Crall/Claude Opus 5 Apache-2.0 notices remain. This is others improving our contributed code. |
| [#39742](https://github.com/TauCetiProject/TauCeti/pull/39742) | tauceti-redteam[bot] | Moves `isSelfAdjoint_of_surjective_addSub` to `PairShift`, replaces its proof by a native pair-shift reduction, deletes `dense_domain_of_surjective_add_I`. The module explicitly preserves DKPS/Spectra formulation ancestry and says the current proof is new. |
| [#34547](https://github.com/TauCetiProject/TauCeti/pull/34547), NoncommutativeGeometry N5 | tauceti-ai-for-science | General Hilbert-basis diagonal partial map, domain/closedness/adjoint/self-adjointness and eigenbasis calculus overlap our maximal `lpDiagonal` donor. Other submitter; no DKPS citation/descent found in the inspected PR/module. Related mathematics already developed here, but direct proof reuse is unknown. |

Exact introducing commits (all ancestors of the inspected main):

- #27804: `993a5a824395596d7c3d4e178aa62a8a8e82c167`.
- #38148: `319186790ad16c0efd2951975077a03f2288dcbd`.
- #37810: `ccb6b9ddd6558399086d839f2a8f8b65e21ada92`.
- #41373: `4783d2bf60c4dfa93fbec59ab0005cfd6f960644`.
- #29798: `4e060c394cae90c11fabbd39d8b3087a12ef9de4`.
- #36869: `154b8c33283c59577438ca90641345115e1415f2`.
- #39742: `dafb66493a8a59a32affd8d826306fc46633ea05`.
- #34547: `f16b3e079896faf1c75dfcb8c498ebdb87230eed`.

**Consumption plan at the initial audit (items 1–4 completed by the checkpoint below):**

1. Upgrade to an accepted Tau Ceti revision together with its exact Mathlib
   inputs. Latest main still uses Lean v4.36.0-rc2 but Mathlib is now
   `e8ba86fa9744dd8d90f48c1752bc735f61a4ca81`, compared with DKPS's
   `1b1ccf4b088b32fa3f23f2de1127433254a81e1e`. Treat this as a real dependency
   migration, not a pin-only documentation edit. No pin or cache was changed here.
2. Replace `isQuarterAcute_of_orderedFormGap`'s proof engine in
   `DavisKahan/InfiniteDimensional/TanTwoTheta/QuarterAcuteFormGap.lean` by
   `Submodule.projectionGap_lt_sqrt_two_div_two_of_orderedFormGap`, with its
   native `LowerFormBoundOn`/`UpperFormBoundOn` premises. Consume the shared
   native reflection/form lemmas; preserve paper-facing names and genuinely
   extra non-strict/real/unbounded results. Existing callers include
   `SelectedBranchSymmetricNorming` and `OffDiagonalSpectralRepulsion`.
3. Compare `TauCeti.LinearPMap.lpDiagonal` and its `Memℓp` domain, density and
   self-adjointness proofs in `LinearPMap/DiagonalMultiplication.lean` with
   `HilbertBasis.diagonalPMap`/`mem_diagonalPMap_domain_iff_memℓp`/
   `dense_diagonalPMap_domain`/`isSelfAdjoint_diagonalPMap`, using the native
   Hilbert basis of `lp`. Preserve arbitrary index universes and RCLike
   star-fixed coefficient scope, and migrate the Section 9 `DomainLimitation`
   consumer. This representation reduction has not yet been compiled locally.
4. Compare `norm_comp_starProjection_orthogonal_eq_sSup_unitClosedBall` with
   `ContinuousLinearMap.sSup_image_inter_unitClosedBall_eq_nnNorm_comp_subtypeL`
   and `singularValue_eq_iInf_sSup_image_orthogonal_inter_unitClosedBall`.
   Keep its original incomplete-ambient scope when reducing projection to
   restriction; the native global infimum theorem assumes complete source.
   NNReal/real and subtype/ambient-set conversions require actual proof work.
5. Use the Rosenblum and representation-transport APIs directly where needed;
   do not delete local quantitative Sylvester bounds merely because uniqueness
   or a finite-dimensional dilation specialization is now available.

Compatibility work to include with the pin update: #39742 requires an explicit
`LinearPMap.PairShift` import for the remaining spectral-measure construction
caller of `isSelfAdjoint_of_surjective_addSub`. #34851 drops density and makes
`T` explicit in `adjoint_smul`; #36869 changes `dense_adjoint_domain` to take
closability. PVM #40245 renames `proj_range_mono` to `range_proj_mono`; #40244
removes the duplicate `diag_univ_toReal` in favor of `diag_real_univ`.
Check actual consumers rather than introducing compatibility facades.

Additional accepted infrastructure is recorded in the campaign evidence:
#29256 compact finite-codimensional restriction, #37118 self-adjointness of
`T†T` (explicitly KLS-derived, **not DKPS**), #38071 compact-resolvent Green
operators, #37506 bounded Hilbert-basis diagonal operators, and #38964/#38990
polar normalization/smoothness. These are related APIs, not newly certified
completions of our old 899-item index. The s-number sequence work
#33152/#34507/#35196/#35664/#39075/#40235, WOT/ultraweak/Kaplansky results
#31768/#33385/#33606/#31516, and Lomonosov/transitivity #34513/#30727 belong
to other roadmaps; their existence is not evidence of DKPS proof ancestry.

Within the ninth indexed family, Toeplitz #29209 (monomial index), #28098
(continuous-symbol Fredholm index), #42647 (zero-winding invertibility),
#30505 (boundary multiplier/shift commutant) and #39323 (Fejér kernels)
advance T3, T2 and T1 respectively. These are other contributors' work and
not identified DKPS donors. No entire compound Toeplitz milestone is credited
from these selected statements. #40867 supplies the scalar pp/ac/sc split
for the newer UnboundedOperators UO-C03 target, outside the frozen index;
it does not construct an unbounded spectral PVM.

The refreshed campaign index has 728 accepted coverage claims of 899 atomic
targets: 115 with Erotemic completion PRs only, 607 with others' completion PRs
only, one shared, and five with introducing PR still unknown. These are PR
submission cohorts, not ownership of proofs or mathematical ideas. Seven newly
credited items are SA-B70, SSP-B17/B19/D15 and the already-available native
SA-A17/A18/E22; OI-A37's prior Mathlib-backed completion now has an explicit
Tau Ceti introducing PR. Complex-only SSP-C31 remains partial. #30735 is
closed as covered, without integration. #29129 and #30736 remain open at
`b2079662d849812b32c84672602dd3f023923d23` and
`292a7d472a646809988c8f5fe5ce214dc0eb2eb9` respectively; neither is credited
as accepted. This audit ran no Lake builds and retired no mathematics.


### November 16: consume the accepted quarter-angle, diagonal and closed-ball APIs

The dependency is now accepted Tau Ceti
`086028a6d8d186715b52fac7f3e7b23175ed2dc9`, with its exact Mathlib revision
`e8ba86fa9744dd8d90f48c1752bc735f61a4ca81` and unchanged Lean v4.36.0-rc2.
Every transitive dependency revision matches Tau Ceti's manifest. This replaces
the prior `a67a65006c` / `1b1ccf4b088b` input pair; no dependency points into a
coordination submodule. Mathlib's prebuilt artifacts and Tau Ceti's native
artifact mappings were fetched; the root `.lake` remains on VM-local ext4.

| Local mathematics | Native consumption and preserved scope |
| --- | --- |
| `DavisKahan.isQuarterAcute_of_orderedFormGap` | Its original paper-facing signature remains, with a direct application of `Submodule.projectionGap_lt_sqrt_two_div_two_of_orderedFormGap` and explicit raw-inequality/form-predicate conversions. Arbitrary complete complex Hilbert spaces, zero spaces and nonseparable spaces remain covered. No real or unbounded completion is inferred from this strict bounded result. |
| `reflected_centered_form_lower`, `reflection_anticommutes_of_maps_orthogonal`, `reflectionProduct_add_swap_eq` | These local forwarding/proof engines are deleted. The spectral-repulsion and non-strict consumers apply native `Submodule.reflection_centered_form_lower`, `reflection_mul_eq_neg_mul_of_maps_orthogonal` and `reflection_mul_add_mul_reflection`, respectively. Bundled reflection/composition bridges are local proof equalities, not new public aliases. |
| `LinearPMap/DiagonalMultiplication.lean` | The entire donor is deleted. The Section 9 `diagonalOperator` is directly `HilbertBasis.diagonalPMap` at the coordinate Hilbert basis of `lp`; `diagonalDomain` is its native domain. Source-facing membership, action, self-adjointness, symmetry, density and first-eigenvector declarations retain their names and formulas. No alternate diagonal carrier or ForTauCeti forwarding facade remains. |
| `norm_comp_starProjection_orthogonal_eq_sSup_unitClosedBall` | The redundant local closed-ball formula is deleted. Native `sSup_image_inter_unitClosedBall_eq_nnNorm_comp_subtypeL` is the restricted-norm API and `singularValue_eq_iInf_sSup_image_orthogonal_inter_unitClosedBall` the global min-max API. The genuinely extra incomplete-ambient projection/restriction comparison and spectral-band estimate remain local. |

The non-strict quarter-angle and pointwise strict consequences remain local,
because they support the unbounded source theorem without the uniform positive
constant of the bounded strict theorem. No source-result denominator, printed
hypothesis, norm class or accepted boundary partition is changed. The source
census, result inventory and semantic-surface audit now reference the accepted
native reflection polynomial and diagonal declarations instead of retired names.
`RoadmapBridge.CanonicalConsumers` exercises independent scalar/index universes,
arbitrary RCLike star-fixed diagonal coefficients and the exact native domain;
it also checks the restricted closed-ball identity without completeness or
projection instances, and rejects reintroduction of the retired names.

Provenance remains distinct: #27804 explicitly adapts the original DKPS
Lyapunov/similarity/CFC proof (Jon Crall, OpenAI GPT-5.6 Thinking and Claude
Opus 5, Kitware 2026, Apache-2.0). #34547 and #41373 were submitted by other
contributors; overlap with the earlier local operator/formula is recorded,
without inferring that their proofs copied or adapted DKPS. The deleted
maximal-diagonal donor's Jon Crall/Claude Opus 5 Kitware notices remain in the
manifest, Git history and paper-facing consumer. Current native reductions
and compatibility repairs: OpenAI gpt-6.1-sol.

Compatibility repairs consume the newly canonical locations and premises:
real-algebra and finite-rank modules moved; the gap inverse is now the generic
`IsometricContinuousFunctionalCalculus.isUnit_and_norm_ringInverse_le`;
restriction proofs use `LinearPMap.isInvariant_iff`; Sylvester projection
identities take a reducing subspace; adjoint intertwiners take isometry/coisometry
identities; the eigenvector CFC theorem takes a continuous difference quotient
(obtained from finite spectrum here). Native norm spellings replace deprecated
Mathlib names. Hilbert–Schmidt consequences omit completeness premises that the
accepted native results no longer need. The Acharyya strong-law consumer now
supplies integrability to the generalized upstream API. Public paper-facing
hypotheses and conclusions remain intact.


Validation at this consumption checkpoint, without warnings: the focused
mathematics build passed (8216 jobs), followed by focused compatibility checks.
The final full default `lake build` passed (21907 jobs), then `lake build
Challenge` passed (20085 jobs). The explicit `ResultSemanticSurface` audit
passed (11390 jobs). The maintained source-census compiler probe resolves all
1573 registered declarations against `DavisKahan.All`, and the existing
result-inventory scalar-scope checks pass. This is compiler/registration
evidence, not a new semantic acceptance of the paper.

Final green logs are retained in the shared campaign checkout at
`waves/2026-11-16/accepted-consumption/`; `full5.log.gz` is the final default
checkpoint, `challenge.log.gz` and `audits2.log.gz` are the later validations.
Artifacts were reused incrementally; no clean build was run. The rendered
source-census Markdown was refreshed from its maintained JSON, including prior
unrendered historical notes. No source atoms or boundary partitions changed.


### November 16: prepare the real SSP-C31 quarter-angle transfer

The real branch now has a native-carrier donor in
`ForTauCeti/Analysis/InnerProductSpace/Complexification/{Projection,FormBounds,QuarterAcute}.lean`.
`Submodule.projectionGap_lt_sqrt_two_div_two_of_orderedFormGap_real` concludes
`projectionGap U V < sqrt 2 / 2` under the original ordered form bounds,
invariance, self-adjointness and full off-diagonality assumptions. It uses
accepted #27804 and native Hilbert complexification, without finite dimension,
separability, nontriviality or a small-perturbation hypothesis. The supporting
orthogonal-complement/projection/gap transport and both form-bound equivalences
need no ambient completeness. No second complexification carrier is introduced.

The source is explicitly adapted from the real transfer in
`SelectedBranchSymmetricNormingReal.lean` and its `Subspace.lean` /
`FormTransport.lean` dependencies at DKPS `f2c90f512`; Jon Crall and Claude
Opus 5, Kitware 2026, Apache-2.0. Current native-carrier adaptation and reverse
form-bound implications: OpenAI gpt-6.1-sol. This extends our accepted complex
C31 branch; it does not attribute the native complexification implementation
itself to this new port.

Focused transport (5554 jobs), endpoint (6482 jobs), full default (21913 jobs)
and Challenge (20085 jobs) pass without warnings. Exact dependency inputs are
unchanged from the accepted-consumption checkpoint above. The upstream packet
is `waves/2026-11-16/c31-real/` in the shared campaign repo. Submission and
integration remain separate: the real branch is prepared, not accepted, and
full real/complex C31 must remain partial in the accepted-item census until it
lands. No further roadmap item is credited by this preparation.

Prepared upstream branch: `port-ssp-c31-real-quarter-acute`,
`706bff9b65aa580d75506e6b6075a1096b53cce2`, based only on accepted
`086028a6d8d186715b52fac7f3e7b23175ed2dc9`. It changes the existing
`Complexification.lean`, `QuadraticForm/Bounds.lean` and
`DoubleAngle/QuarterAcute.lean`; nine new public declarations, no parallel
carrier or forwarding aliases. The focused upstream build passed (6475 jobs),
as did 15 environment linters on 55 declarations plus 71 generated, standard
axioms, raw-hypothesis/incomplete-ambient/zero-space examples and full source
header/text style. Selected live connector overlap searches returned no open
C31/theorem-term matches. The VM has no `gh`, so the host script must still run
the existing live all-open collision preflight before publication. The
source-review packet explicitly identifies a same-agent second source pass,
not an independent model or upstream approval. Q3's lack of a proof of logical
irredundancy of every printed hypothesis is disclosed rather than invented.

### 2026-11-17 — Cayley coordinate review repair (SA-E01, still unmerged)

The real inverse Cayley coordinate is factored into
`ForTauCeti/Analysis/Complex/Cayley/Inverse.lean`; the existing spectral-measure
construction consumes it. Its forward inverse law now covers every complex
parameter, including the totalized pole `-i`. The reverse law reduces through
Tau Ceti’s existing closed-half-plane bijection and strict-disc criterion,
without another denominator-algebra proof. This is a revision of the DKPS donor,
not consumption of an accepted spectral-PVM API. Kitware/Apache-2.0 and
Jon Crall/Claude Opus 5 ancestry are retained; the current proof revision is by
OpenAI gpt-6.1-sol.

The corresponding repair of open #29129 puts complex coordinates in
`Analysis/Complex/UpperHalfPlane/Cayley.lean`, the circle bridge in
`Analysis/Complex/Pick/Nevanlinna.lean`, and the four partial-operator spectral
modules under `LinearPMap/Spectral/`. Projection and diagonal observations remain
explicit rewrite lemmas: their simp attributes are removed to preserve native
PVM normalization. This supersedes the November 16 simp decision above.

Open #30736’s November 17 CI compiled the mathematics, then timed out in the
trusted duplicate audit (exit 124); this is not a compiler rejection. Its repair
removes redundant exponential helper wrappers and uses the accepted bounded
Stone group directly for norm preservation. Neither PR is counted as integrated.
The new real SSP-C31 PR #43455 has green CI and no visible review comments in
the November 17 observation; no unrelated repair is inferred from that status.

Repaired upstream heads are pushed: #29129 `85917941245d60feb2838b94e25de032e229cb0e`
and #30736 `f9632ab81cde7d7b8dd8d8455c8f5059219a675d`. Both branches merge
accepted main `0642eae29e0a59ef798d04de325386445906e755`, with a separate
Mathlib `048fffa1dbcd080d3058fab41d8c188168595c22` cache. DKPS retains
its exact `086028a6d8d1` / `e8ba86fa9744` pins. Both upstream focused builds,
15 environment linters, standard axiom reports and full source-style checks pass.
The root Rosenblum consumer now bridges coordinates with `cayleyInv_def`
explicitly instead of relying on definition unfolding. The campaign's
`waves/2026-11-17` packet preserves actual review evidence and the metadata-only
host command, because the GitHub connector denied description edits with 403.

Final DKPS validation after explicit Rosenblum bridges: focused construction
6538 jobs and Rosenblum 6640 jobs, full default build 21919 jobs, and Challenge
20091 jobs all pass without warnings. Shared campaign packet `waves/2026-11-17/donor/`
retains the final successful logs. The first full attempt exposed those two
definition-unfolding dependencies; it is not cited as successful evidence.

Later November 17 #29129 proof-quality findings 4601840758/4601867446 request
explaining the explicit `surjOn` target-set conversion. Pushed follow-up
`0a85d596da2d7bad3fe178a69713133b0493a303` adds that explanation; the DKPS
coordinate donor carries the same two comments. Non-comment source is unchanged
in both files, so the preceding build/linter/axiom evidence applies without
rerunning builds. The campaign packet retains the actual comments and follow-up
patch. This remains an open submission, not an integration.

### 2026-11-20 — accepted real SSP-C31 and canonical dependency migration

[#43455](https://github.com/TauCetiProject/TauCeti/pull/43455) is integrated as
`b80c0b9f49c3aa97cc22115f7d7d3a2361112d25`, ancestor of accepted main
`8794ab329bb60340fa690a2902cf995f0571721b`. The accepted head is
`706bff9b65aa580d75506e6b6075a1096b53cce2`; GitHub’s `merged=false` does not
negate the verified Bors integration. It was submitted by Erotemic and explicitly
adapts DKPS, with Jon Crall/Claude Opus 5/Kitware Apache-2.0 notices and the
native-carrier revision by OpenAI gpt-6.1-sol retained. The original anchors
and all original declaration names remain in the extraction manifest.

The real endpoint
`Submodule.projectionGap_lt_sqrt_two_div_two_of_orderedFormGap_real` and its
projection/form transport are now consumed from their accepted owning modules:
`Complexification`, `QuadraticForm.Bounds` and `DoubleAngle.QuarterAcute`. The
three duplicate donor modules `Complexification/{Projection,FormBounds,QuarterAcute}`
are deleted without compatibility aliases. Transport retains incomplete ambient
scope; the endpoint retains arbitrary complete real Hilbert spaces, including
zero and nonseparable spaces. Together with accepted complex #27804, this
completes the real/complex SSP-C31 roadmap item; it does not complete the full
Davis–Kahan source theorem or its unbounded/UI-norm obligations. Paper-specific
transport and stronger norm statements remain where not superseded.

The accepted pin uses Lean v4.37.0-rc1 and exact Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Compatibility changes replace
compiler-diagnosed subtype numeric projections with named fields, adopt renamed
Mathlib declarations, give the now-explicit scalar parameter to spectral
compactness/closedness, and use native eNorm/spectral-radius and strengthened
spectral norm bounds. No linter is disabled; public paper-facing conclusions
retain their mathematical scope. The unused `NormOneClass` premise of the
reusable measurable-CFC theorem is dropped because the native norm bound no
longer needs it. Zero-dimensional matrix arguments remain valid.

A further exact collision identifies accepted
`Continuous.withLpProdMap`, integrated in Forgejo
[PR #630](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/630),
commit `40822675c0a7f156b9534f0f95edf0087bed8475`, accepted head
`2fffedc4c07360fb21667cdee08ebeb84ec2f40f`. The target is HeegaardFloer
F1.3; no extra OperatorTheory item credit is inferred. Native continuity has the
full local normed-field/topological-parameter scope. Delete the local
`ForTauCeti/Analysis/Normed/Lp/ProdLp.lean` proof and migrate its three imports.
The same integration supplies block multiplication and star facts, so retire
local `ContinuousLinearMap.mul_withLpProdMap` and `star_withLpProdMap` from
`SchattenTransportRestriction`, migrate multiplication rewrites with the native
equality’s opposite orientation, and retain the genuine block-unitarity
consequence. Local sources: `2ef2b5c65` at those paths; Jon Crall / GPT-6,
Kitware 2026, Apache-2.0. No direct proof-descent disclosure was found in that
integration; overlapping prior local work and accepted work are recorded
without inferring that the other contributor used DKPS.

[#41596](https://github.com/TauCetiProject/TauCeti/pull/41596), submitted by
roed-math, is integrated as `81171bd524be1b4f119bb36877630bb96aaed6f8`
(accepted head `81ac90ae300b8a13dab49958b113afdcfb02fa71`), also on the new pin.
Its `LinearPMap.spectralPVM` is exactly the same Cayley-PVM pushforward proposed
in our #29129, at arbitrary complete complex Hilbert scope. It also proves
null mass at the pole, resolvent representation, domain-aware intertwining and
commutation, spectral support and one-/two-sided form bounds. The concrete
`LinearPMap/ProjValMeasure.lean` declarations, not a title or closure, establish
the overlap. DKPS’s earlier local spectral-measure development and roadmap
priority remain recorded; this integration contains no explicit DKPS proof
descent disclosure, so that relationship remains unknown. Our #29129 has not
integrated. The user approved closing it as superseded; the connector denied
closure with 403, so closure remains pending the credentialed host command.
Consumption of every remaining local spectral-PVM donor is a separate scope
review; this checkpoint does not claim they have all been retired.

#30736’s previous head `f9632ab81cde7d7b8dd8d8455c8f5059219a675d` has green
CI, but unresolved reuse finding 4496947546 requires replacing its direct
Duhamel proof by native
`Semigroups.norm_exp_smul_sub_exp_smul_apply_le_of_commute`. Both the donor and
upstream repair now use bounds one after scalar restriction, transporting exp
with `NormedSpace.map_exp`; negative times reduce by negating the generators.
The original Spectra/DKPS notices are preserved as historical ancestry, without
claiming the accepted generic semigroup proof was written here. The repair
retains the same pointwise and compact-time mathematical scope.

Final validation for this dependency/consumption slice: focused continuation
and general sine consumers pass; full default `lake build` passes (22006 jobs),
`lake build Challenge` passes (20176 jobs), and the original C31 scope examples
pass against the accepted APIs, including incomplete ambient transport and an
actual zero-dimensional endpoint invocation. No warnings remain. Final logs
and source scope checks are retained in the shared campaign
`waves/2026-11-20/donor/` packet, outside VM-local caches. Initial failing
compatibility attempts are not cited as successful validation. #30736 repair
`f66f208634db1600402ddae517062826db1fd348` also has green upstream build, scope
and bump-guard checks (run 44779553235), with reviewer clearance still pending.
The user-authorized #29129 closure remains pending the credentialed host script
because the connector returned 403; it is not falsely recorded as closed.
