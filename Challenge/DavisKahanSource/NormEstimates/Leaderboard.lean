module

public import DavisKahan.Sources.DavisKahan1970.Section456WhereDefinedNorms
public import DavisKahan.Sources.DavisKahan1970.Section4DirectRotationSource
public import DavisKahan.Sources.DavisKahan1970.Section5BanachSylvester
public import DavisKahan.Sources.DavisKahan1970.Section6SourceScope
public import DavisKahan.Sources.DavisKahan1970.SinTwoThetaCommonDomain
public import Challenge.DavisKahanSource.AngleVocabulary
public import Challenge.DavisKahanSource.HeadlineSine.Leaderboard
public import Challenge.DavisKahanSource.NormEstimates.RotationSylvesterSolution

/-! Production proofs of the Davis–Kahan 1970 source statements. -/

public section

#print axioms DavisKahanStandalone.proposition4_1_directRotation_sourceExact_complex
#print axioms DavisKahanStandalone.proposition4_1_directRotation_sourceExact_real
#print axioms DavisKahanStandalone.corollary4_1_directRotation_whereDefinedUIN_complex
#print axioms DavisKahanStandalone.corollary4_1_directRotation_whereDefinedUIN_real
#print axioms DavisKahanStandalone.proposition4_3_directRotation_whereDefinedUIN_complex
#print axioms DavisKahanStandalone.proposition4_3_directRotation_whereDefinedUIN_real
#print axioms DavisKahanStandalone.theorem5_1_banach_sylvester_banachScope
#print axioms DavisKahanStandalone.theorem5_2_whereDefinedUIN_complex
#print axioms DavisKahanStandalone.theorem5_2_whereDefinedUIN_real
#print axioms TauCeti.DavisKahan1970.lemma6_1_sourceOperators_whereDefinedUIN_complex
#print axioms TauCeti.DavisKahan1970.lemma6_1_sourceOperators_whereDefinedUIN_real
#print axioms TauCeti.DavisKahan1970.lemma6_1_converse_sourceOperators_whereDefinedUIN_complex
#print axioms TauCeti.DavisKahan1970.lemma6_1_converse_sourceOperators_whereDefinedUIN_real
#print axioms TauCeti.DavisKahan1970.lemma6_2_whereDefinedUIN_rclike
#print axioms TauCeti.DavisKahan1970.proposition6_1_commonDomain_whereDefinedUIN_rclike
#print axioms TauCeti.DavisKahan1970.theorem6_1_whereDefinedUIN_complex
#print axioms TauCeti.DavisKahan1970.theorem6_1_whereDefinedUIN_real
#print axioms TauCeti.DavisKahan1970.theorem6_2_vacuity_sourceExact_complex
#print axioms TauCeti.DavisKahan1970.theorem6_2_vacuity_sourceExact_real
#print axioms TauCeti.DavisKahan1970.lemma6_3_leakage_separable_complex
#print axioms TauCeti.DavisKahan1970.lemma6_3_leakage_separable_real

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- S2-sin-two-theta. The directed residual and ambient perturbation estimates. -/
theorem sinTwoTheta
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜)
    {A T : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A) (hT : IsSelfAdjoint T)
    (hdom : T.domain = A.domain)
    {P Q : Submodule 𝕜 E} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (hP : A.IsReducing P) (hQ : T.IsReducing Q)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : FormBoundedSylvesterGap
      (T.restrict (LinearPMap.isInvariant_iff.mp hQ.isInvariant))
      (T.restrict (LinearPMap.isInvariant_iff.mp hQ.orthogonal.isInvariant)) δ) :
    (∀ R : P →L[𝕜] E,
      (∀ p : P, ∀ hp : (p : E) ∈ T.domain,
        T ⟨(p : E), hp⟩ = A ⟨(p : E), by rw [← hdom]; exact hp⟩ + R p) →
      N.Mem (directedSinTwoAngle P Q) → N.Mem R →
        δ * N.gaugeReal (directedSinTwoAngle P Q) ≤ 2 * N.gaugeReal R) ∧
    (∀ B : E →L[𝕜] E, B.IsSymmetric →
      T = (B.toLinearMap +ᵥ A) →
      N.Mem (ambientSinTwoAngle P Q) → N.Mem B →
        δ * N.gaugeReal (ambientSinTwoAngle P Q) ≤ 2 * N.gaugeReal B) := by
  have h := TauCeti.DavisKahan1970.sinTwoTheta_commonDomain_whereDefinedUIN_rclike
    N.toSource hA hT hdom hP hQ hδ hgap.toSource
  rw [TauCeti.DavisKahan.Angle.sinTwoAngleOperator_eq_modulus_starProjection_sub P Q] at h
  exact h

end DavisKahanStandalone

#print axioms DavisKahanStandalone.sinTwoTheta
