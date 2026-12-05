module

public import Challenge.DavisKahanSource.NormEstimates.DoubleAngleConformance
public import Challenge.DavisKahanSource.NormEstimates.RotationSylvesterConformance
public import DavisKahan.Sources.DavisKahan1970.Ideals.WhereDefinedNormTransfer
public import DavisKahan.Sources.DavisKahan1970.Section3Proposition32
public import DavisKahan.Sources.DavisKahan1970.Section6AppendixLeakageReal
public import DavisKahan.Sources.DavisKahan1970.Section6SourceNormClass

/-! Independent statements for the Davis–Kahan 1970 source results. -/

public section

set_option warn.sorry false

section

namespace TauCeti.DavisKahan1970

open TauCeti TauCeti.DavisKahan TauCeti.DavisKahan.ExactSinTheta

open TauCeti.DavisKahan.Angle TauCeti.DavisKahan.Sylvester

open scoped InnerProductSpace

noncomputable section

universe u v

section GeneralizedSineComplex

/-- DK-6.1-thm. -/
theorem theorem6_1_whereDefinedUIN_complex
    {E₀' F₀' : Type v}
    [NormedAddCommGroup E₀'] [InnerProductSpace ℂ E₀'] [CompleteSpace E₀']
    [NormedAddCommGroup F₀'] [InnerProductSpace ℂ F₀'] [CompleteSpace F₀']
    {E F G H : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (A : E →ₗ.[ℂ] E) (A₀ : F →ₗ.[ℂ] F) (Λ₁ : G →ₗ.[ℂ] G)
    (E₀ : F →L[ℂ] E) (F₀ : H →L[ℂ] E) (F₁ : G →L[ℂ] E) (R : F →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidualEquation A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {ε : ℝ} (hε : 0 < ε) (hframe : LowerFrameBound E₀ ε)
    {δ : ℝ} (hδ : 0 < δ) (hgap : DavisKahan.Sylvester.FormBoundedSylvesterGap A₀ Λ₁ δ)
    (S : SinThetaRepresentativeAcross (E₀ := E₀') (F₀ := F₀')
      (directedSinThetaOperator E₀ F₀ hframe hε)) :
    N.Mem S.operator → N.Mem R →
      δ * ε * N.gaugeReal S.operator ≤ N.gaugeReal R := by
  sorry

end GeneralizedSineComplex

section GeneralizedSineReal

/-- DK-6.1-thm. -/
theorem theorem6_1_whereDefinedUIN_real
    {E₀' F₀' : Type v}
    [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [CompleteSpace E₀']
    [NormedAddCommGroup F₀'] [InnerProductSpace ℝ F₀'] [CompleteSpace F₀']
    {E F G H : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (A : E →ₗ.[ℝ] E) (A₀ : F →ₗ.[ℝ] F) (Λ₁ : G →ₗ.[ℝ] G)
    (E₀ : F →L[ℝ] E) (F₀ : H →L[ℝ] E) (F₁ : G →L[ℝ] E) (R : F →L[ℝ] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidualEquation A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {ε : ℝ} (hε : 0 < ε) (hframe : LowerFrameBound E₀ ε)
    {δ : ℝ} (hδ : 0 < δ) (hgap : DavisKahan.Sylvester.FormBoundedSylvesterGap A₀ Λ₁ δ)
    (S : SinThetaRepresentativeAcross (E₀ := E₀') (F₀ := F₀')
      (directedSinThetaOperatorReal E₀ F₀ hframe hε)) :
    N.Mem S.operator → N.Mem R →
      δ * ε * N.gaugeReal S.operator ≤ N.gaugeReal R := by
  sorry

end GeneralizedSineReal

section Pinching

variable {E : Type v}

/-- DK-6.2-lem. -/
theorem lemma6_2_whereDefinedUIN_rclike {𝕜 : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} 𝕜)
    (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    {K : E →L[𝕜] E} :
    N.Mem (diagonalPair U V K) → N.Mem K →
      N.gaugeReal (diagonalPair U V K) ≤ N.gaugeReal K := by
  sorry

end Pinching

section SymmetricSine

/-- DK-6.1-prop. -/
theorem proposition6_1_commonDomain_whereDefinedUIN_rclike
    {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜)
    {A B : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hU : _root_.LinearPMap.IsReducing A U)
    (hV : _root_.LinearPMap.IsReducing B V)
    (Hop : E →L[𝕜] E) (hdomain : A.domain = B.domain)
    (hperturbation : ∀ (x : E) (hxA : x ∈ A.domain) (hxB : x ∈ B.domain),
      B ⟨x, hxB⟩ - A ⟨x, hxA⟩ = Hop x)
    {δ : ℝ} (hδ : 0 < δ)
    (hgapUV : DavisKahan.Sylvester.FormBoundedSylvesterGap
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hU.isInvariant))
      (B.restrict (_root_.LinearPMap.isInvariant_iff.mp hV.orthogonal.isInvariant)) δ)
    (hgapVU : DavisKahan.Sylvester.FormBoundedSylvesterGap
      (B.restrict (_root_.LinearPMap.isInvariant_iff.mp hV.isInvariant))
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hU.orthogonal.isInvariant)) δ) :
    N.Mem (DavisKahan.Angle.ambientSinThetaOperator U V) → N.Mem Hop →
      δ * N.gaugeReal (DavisKahan.Angle.ambientSinThetaOperator U V) ≤ N.gaugeReal Hop := by
  sorry

end SymmetricSine

/-- DK-6.1-lem. -/
theorem lemma6_1_sourceOperators_whereDefinedUIN_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (Ω Γ : Submodule ℂ E) [Ω.HasOrthogonalProjection] [Γ.HasOrthogonalProjection]
    (K L : E →L[ℂ] E)
    (h₀ : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ,
      M.Mem (projectionBlock Ω Γ K) →
        M.Mem (projectionBlock Ω Γ L) →
        M.gaugeReal (projectionBlock Ω Γ K) ≤ M.gaugeReal (projectionBlock Ω Γ L))
    (h₁ : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ,
      M.Mem (projectionBlock Ωᗮ Γᗮ K) →
        M.Mem (projectionBlock Ωᗮ Γᗮ L) →
        M.gaugeReal (projectionBlock Ωᗮ Γᗮ K) ≤ M.gaugeReal (projectionBlock Ωᗮ Γᗮ L)) :
    N.Mem (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) →
      N.Mem (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) →
      N.gaugeReal (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) ≤
        N.gaugeReal (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) := by
  sorry

/-- DK-6.1-lem. -/
theorem lemma6_1_converse_sourceOperators_whereDefinedUIN_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (Ω Γ : Submodule ℂ E) [Ω.HasOrthogonalProjection] [Γ.HasOrthogonalProjection]
    (K L : E →L[ℂ] E)
    (hK : ContinuousLinearMap.SameSingularValues (projectionBlock Ω Γ K) (projectionBlock Ωᗮ Γᗮ K))
    (hL : ContinuousLinearMap.SameSingularValues (projectionBlock Ω Γ L) (projectionBlock Ωᗮ Γᗮ L))
    (hsum : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ,
      M.Mem (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) →
        M.Mem (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) →
        M.gaugeReal (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) ≤
        M.gaugeReal (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L)) :
    N.Mem (projectionBlock Ω Γ K) →
      N.Mem (projectionBlock Ω Γ L) →
      N.gaugeReal (projectionBlock Ω Γ K) ≤ N.gaugeReal (projectionBlock Ω Γ L) := by
  sorry

/-- DK-6.1-lem. -/
theorem lemma6_1_sourceOperators_whereDefinedUIN_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (Ω Γ : Submodule ℝ E) [Ω.HasOrthogonalProjection] [Γ.HasOrthogonalProjection]
    (K L : E →L[ℝ] E)
    (h₀ : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ,
      M.Mem (projectionBlock Ω Γ K) →
        M.Mem (projectionBlock Ω Γ L) →
        M.gaugeReal (projectionBlock Ω Γ K) ≤ M.gaugeReal (projectionBlock Ω Γ L))
    (h₁ : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ,
      M.Mem (projectionBlock Ωᗮ Γᗮ K) →
        M.Mem (projectionBlock Ωᗮ Γᗮ L) →
        M.gaugeReal (projectionBlock Ωᗮ Γᗮ K) ≤ M.gaugeReal (projectionBlock Ωᗮ Γᗮ L)) :
    N.Mem (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) →
      N.Mem (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) →
      N.gaugeReal (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) ≤
        N.gaugeReal (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) := by
  sorry

/-- DK-6.1-lem. -/
theorem lemma6_1_converse_sourceOperators_whereDefinedUIN_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (Ω Γ : Submodule ℝ E) [Ω.HasOrthogonalProjection] [Γ.HasOrthogonalProjection]
    (K L : E →L[ℝ] E)
    (hK : ContinuousLinearMap.SameSingularValues (projectionBlock Ω Γ K) (projectionBlock Ωᗮ Γᗮ K))
    (hL : ContinuousLinearMap.SameSingularValues (projectionBlock Ω Γ L) (projectionBlock Ωᗮ Γᗮ L))
    (hsum : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ,
      M.Mem (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) →
        M.Mem (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) →
        M.gaugeReal (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) ≤
        M.gaugeReal (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L)) :
    N.Mem (projectionBlock Ω Γ K) →
      N.Mem (projectionBlock Ω Γ L) →
      N.gaugeReal (projectionBlock Ω Γ K) ≤ N.gaugeReal (projectionBlock Ω Γ L) := by
  sorry

end

end TauCeti.DavisKahan1970

end

section

open scoped ENNReal

namespace TauCeti

namespace DavisKahan1970

open DavisKahan

open DavisKahan.ExactSinTheta

noncomputable section

universe v

section Theorem62Vacuity

variable {E₀' F₀' : Type v} {E F G H : Type v}

/-- DK-6.2-thm. -/
theorem theorem6_2_vacuity_sourceExact_complex
    [NormedAddCommGroup E₀'] [InnerProductSpace ℂ E₀'] [CompleteSpace E₀']
    [NormedAddCommGroup F₀'] [InnerProductSpace ℂ F₀'] [CompleteSpace F₀']
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : E →ₗ.[ℂ] E) (A₀ : F →ₗ.[ℂ] F) (Λ₁ : G →ₗ.[ℂ] G)
    (E₀ : F →L[ℂ] E) (F₀ : H →L[ℂ] E) (F₁ : G →L[ℂ] E) (R : F →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidualEquation A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {ε : ℝ} (hε : 0 < ε) (hframe : LowerFrameBound E₀ ε)
    {δ : ℝ} (hδ : 0 < δ) (hdist : PairwiseSpectrumGap A₀ Λ₁ δ)
    (S : SinThetaRepresentativeAcross (E₀ := E₀') (F₀ := F₀')
      (sectionSixSinThetaBlock E₀ F₁ hframe hε)) :
    ENNReal.ofReal (δ * ε) * ((OperatorIdealFamily.hilbertSchmidt _).gauge S.operator) ≤
      ((OperatorIdealFamily.hilbertSchmidt _).gauge R) := by
  sorry

/-- DK-6.2-thm. -/
theorem theorem6_2_vacuity_sourceExact_real
    [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [CompleteSpace E₀']
    [NormedAddCommGroup F₀'] [InnerProductSpace ℝ F₀'] [CompleteSpace F₀']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : E →ₗ.[ℝ] E) (A₀ : F →ₗ.[ℝ] F) (Λ₁ : G →ₗ.[ℝ] G)
    (E₀ : F →L[ℝ] E) (F₀ : H →L[ℝ] E) (F₁ : G →L[ℝ] E) (R : F →L[ℝ] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidualEquation A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {ε : ℝ} (hε : 0 < ε) (hframe : LowerFrameBound E₀ ε)
    {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ lam ∈ _root_.LinearPMap.realSpectrum A₀,
      ∀ α ∈ _root_.LinearPMap.realSpectrum Λ₁, δ ≤ |lam - α|)
    (S : SinThetaRepresentativeAcross (E₀ := E₀') (F₀ := F₀')
      (sectionSixSinThetaBlockReal E₀ F₁ hframe hε)) :
    ENNReal.ofReal (δ * ε) * ((OperatorIdealFamily.hilbertSchmidt _).gauge S.operator) ≤
      ((OperatorIdealFamily.hilbertSchmidt _).gauge R) := by
  sorry

end Theorem62Vacuity

section Lemma63

/-- DK-6.3-lem. -/
theorem lemma6_3_leakage_separable_complex {E' F' : Type v}
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [TopologicalSpace.SeparableSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    [TopologicalSpace.SeparableSpace F']
    (K : E' →L[ℂ] F')
    (P : Submodule ℂ E') [P.HasOrthogonalProjection]
    (Q : Submodule ℂ F') [Q.HasOrthogonalProjection]
    (n : ℕ) (hn : 0 < n) (η : ℝ) (hη : 0 < η)
    (hKP : K ∘L P.starProjection = Q.starProjection ∘L K ∘L P.starProjection)
    (hrankP : P.starProjection.rank ≤ (n : Cardinal))
    (hrankQ : Q.starProjection.rank ≤ (n : Cardinal))
    (hnear : Section6Appendix.approximationEnergy (K ∘L P.starProjection) n >
      Section6Appendix.approximationEnergy K n - η ^ 2) :
    ‖Q.starProjection ∘L K ∘L (1 - P.starProjection)‖ < η := by
  sorry

/-- DK-6.3-lem. -/
theorem lemma6_3_leakage_separable_real {E' F' : Type v}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [TopologicalSpace.SeparableSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
    [TopologicalSpace.SeparableSpace F']
    (K : E' →L[ℝ] F')
    (P : Submodule ℝ E') [P.HasOrthogonalProjection]
    (Q : Submodule ℝ F') [Q.HasOrthogonalProjection]
    (n : ℕ) (hn : 0 < n) (η : ℝ) (hη : 0 < η)
    (hKP : K ∘L P.starProjection = Q.starProjection ∘L K ∘L P.starProjection)
    (hrankP : P.starProjection.rank ≤ (n : Cardinal))
    (hrankQ : Q.starProjection.rank ≤ (n : Cardinal))
    (hnear : Section6Appendix.approximationEnergy (K ∘L P.starProjection) n >
      Section6Appendix.approximationEnergy K n - η ^ 2) :
    ‖Q.starProjection ∘L K ∘L (1 - P.starProjection)‖ < η := by
  sorry

end Lemma63

end

end DavisKahan1970

end TauCeti

end
