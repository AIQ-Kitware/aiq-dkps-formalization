module

public import DavisKahan.Geometry.Polar.SourceDirectRotation
public import DavisKahan.Sources.DavisKahan1970.Ideals.WhereDefinedNormTransfer
public import DavisKahan.Sources.DavisKahan1970.Section3Proposition32
public import DavisKahan.Sources.DavisKahan1970.Section5BanachNorm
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

section Corollary41Complex

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- DK-4.1-cor. -/
theorem corollary4_1_directRotation_whereDefinedUIN_complex
    [TopologicalSpace.SeparableSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (TauCeti.principalSineOperator U V))
    (D : H →L[ℂ] H) (hD : DavisKahan.IsSourceDirectRotation U V D)
    (W : H →L[ℂ] H) (hWunitary : W ∈ unitary (H →L[ℂ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    N.Mem ((1 - D) ∘L U.starProjection) → N.Mem ((1 - W) ∘L U.starProjection) →
      N.gaugeReal ((1 - D) ∘L U.starProjection) ≤
        N.gaugeReal ((1 - W) ∘L U.starProjection) := by
  sorry

end Corollary41Complex

section Proposition43Complex

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- DK-4.3-prop. -/
theorem proposition4_3_directRotation_whereDefinedUIN_complex
    [TopologicalSpace.SeparableSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (TauCeti.principalSineOperator U V))
    (D : H →L[ℂ] H) (hD : DavisKahan.IsSourceDirectRotation U V D)
    (W : H →L[ℂ] H) (hWunitary : W ∈ unitary (H →L[ℂ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    N.Mem ((1 - star D) * (1 - D)) → N.Mem ((1 - star W) * (1 - W)) →
      N.gaugeReal ((1 - star D) * (1 - D)) ≤ N.gaugeReal ((1 - star W) * (1 - W)) := by
  sorry

end Proposition43Complex

section SylvesterComplex

/-- DK-5.2-thm. -/
theorem theorem5_2_whereDefinedUIN_complex
    {E F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ) {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {X R : F →L[ℂ] E} {c δ : ℝ} (hδ : 0 < δ)
    (hAlow : TauCeti.LinearPMap.SemiboundedBelow A (c + δ))
    (hBhigh : TauCeti.LinearPMap.SemiboundedAbove B c)
    (hsyl : _root_.LinearPMap.SylvesterEquation A B X R) :
    N.Mem X → N.Mem R →
      δ * N.gaugeReal X ≤ N.gaugeReal R := by
  sorry

end SylvesterComplex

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

section Corollary41Real

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- DK-4.1-cor. -/
theorem corollary4_1_directRotation_whereDefinedUIN_real
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (TauCeti.principalSineOperator U V))
    (D : E →L[ℝ] E) (hD : DavisKahan.IsSourceDirectRotation U V D)
    (W : E →L[ℝ] E) (hWunitary : W ∈ unitary (E →L[ℝ] E))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    N.Mem ((1 - D) ∘L U.starProjection) → N.Mem ((1 - W) ∘L U.starProjection) →
      N.gaugeReal ((1 - D) ∘L U.starProjection) ≤
        N.gaugeReal ((1 - W) ∘L U.starProjection) := by
  sorry

end Corollary41Real

section Proposition43Real

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- DK-4.3-prop. -/
theorem proposition4_3_directRotation_whereDefinedUIN_real
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (TauCeti.principalSineOperator U V))
    (D : E →L[ℝ] E) (hD : DavisKahan.IsSourceDirectRotation U V D)
    (W : E →L[ℝ] E) (hWunitary : W ∈ unitary (E →L[ℝ] E))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    N.Mem ((1 - star D) * (1 - D)) → N.Mem ((1 - star W) * (1 - W)) →
      N.gaugeReal ((1 - star D) * (1 - D)) ≤ N.gaugeReal ((1 - star W) * (1 - W)) := by
  sorry

end Proposition43Real

section SylvesterReal

/-- DK-5.2-thm. -/
theorem theorem5_2_whereDefinedUIN_real
    {E F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ) {A : E →ₗ.[ℝ] E} {B : F →ₗ.[ℝ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {X R : F →L[ℝ] E} {c δ : ℝ} (hδ : 0 < δ)
    (hAlow : TauCeti.LinearPMap.SemiboundedBelow A (c + δ))
    (hBhigh : TauCeti.LinearPMap.SemiboundedAbove B c)
    (hsyl : _root_.LinearPMap.SylvesterEquation A B X R) :
    N.Mem X → N.Mem R →
      δ * N.gaugeReal X ≤ N.gaugeReal R := by
  sorry

end SylvesterReal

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

section

open TauCeti.DavisKahan.Angle

namespace TauCeti

namespace DavisKahan1970

open scoped InnerProductSpace

open DavisKahan.ExactSinTheta

noncomputable section

universe v

section Complex

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- DK-4.1-prop. -/
theorem proposition4_1_directRotation_sourceExact_complex
    [TopologicalSpace.SeparableSpace H]
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (TauCeti.principalSineOperator U V))
    (D : H →L[ℂ] H) (hD : DavisKahan.IsSourceDirectRotation U V D)
    (W : H →L[ℂ] H) (hWunitary : W ∈ unitary (H →L[ℂ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    (∃ v : {n : ℕ // 0 < TauCeti.principalSineSequence U V n} → U,
        Orthonormal ℂ v ∧
          ∀ n : {n : ℕ // 0 < TauCeti.principalSineSequence U V n},
            TauCeti.principalAngleSequence U V (n : ℕ) ≤
              TauCeti.vectorAngle ℂ (v n : H) (W (v n : H))) ∧
      (∀ n : ℕ,
        ((((1 - D) ∘L U.starProjection).singularValue n : ℝ) : Real) =
          2 * Real.sin (TauCeti.principalAngleSequence U V n / 2)) ∧
      ∀ n : ℕ,
        (((1 - D) ∘L U.starProjection).singularValue n : ℝ) ≤
          (((1 - W) ∘L U.starProjection).singularValue n : ℝ) := by
  sorry

end Complex

section Real

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- DK-4.1-prop. -/
theorem proposition4_1_directRotation_sourceExact_real
    [TopologicalSpace.SeparableSpace E]
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (TauCeti.principalSineOperator U V))
    (D : E →L[ℝ] E) (hD : DavisKahan.IsSourceDirectRotation U V D)
    (W : E →L[ℝ] E) (hWunitary : W ∈ unitary (E →L[ℝ] E))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    (∃ v : {n : ℕ // 0 < TauCeti.principalSineSequence U V n} → U,
        Orthonormal ℝ v ∧
          ∀ n : {n : ℕ // 0 < TauCeti.principalSineSequence U V n},
            TauCeti.principalAngleSequence U V (n : ℕ) ≤
              TauCeti.vectorAngle ℝ (v n : E) (W (v n : E))) ∧
      (∀ n : ℕ,
        ((((1 - D) ∘L U.starProjection).singularValue n : ℝ) : Real) =
          2 * Real.sin (TauCeti.principalAngleSequence U V n / 2)) ∧
      ∀ n : ℕ,
        (((1 - D) ∘L U.starProjection).singularValue n : ℝ) ≤
          (((1 - W) ∘L U.starProjection).singularValue n : ℝ) := by
  sorry

end Real

end

end DavisKahan1970

end TauCeti

end

section

open scoped InnerProductSpace

open Set

namespace TauCeti

namespace DavisKahan1970

universe u v

section BanachSylvester

variable {𝕜 : Type*} [RCLike 𝕜]

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

section BanachScope

/-- DK-5.1-thm. -/
theorem theorem5_1_banach_sylvester_banachScope
    [CompleteSpace X] [CompleteSpace Y]
    (N : CompatibleCrossOperatorNorm (𝕜 := 𝕜) (X := X) (Y := Y))
    (A Ainv : Y →L[𝕜] Y) (B : X →L[𝕜] X)
    (T C : X →L[𝕜] Y) {gamma delta : ℝ}
    (hgamma : 0 ≤ gamma) (hdelta : 0 < delta)
    (hB : ‖B‖ ≤ gamma)
    (hAinv_left : Ainv ∘L A = ContinuousLinearMap.id 𝕜 Y)
    (hAinv_right : A ∘L Ainv = ContinuousLinearMap.id 𝕜 Y)
    (hAinv_norm : ‖Ainv‖ ≤ (gamma + delta)⁻¹)
    (hEq : A ∘L T - T ∘L B = C) :
    delta * N T ≤ N C := by
  sorry

end BanachScope

end BanachSylvester

end DavisKahan1970

end TauCeti

end

section

namespace TauCeti

namespace DavisKahan1970

open TauCeti.DavisKahanExt

open TauCeti.DavisKahan

open TauCeti.DavisKahan.ExactSinTheta

open TauCeti.DavisKahan.Sylvester

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

noncomputable section

universe u v

variable {K : Type u} [RCLike K]

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace K E] [CompleteSpace E]

variable {A T : E →ₗ.[K] E}

variable {P : Submodule K E} [P.HasOrthogonalProjection]

/-- S2-sin-two-theta. -/
theorem sinTwoTheta_commonDomain_whereDefinedUIN_rclike
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} K)
    {A T : E →ₗ.[K] E} (hA : IsSelfAdjoint A) (hT : IsSelfAdjoint T)
    (hdom : T.domain = A.domain)
    {P Q : Submodule K E} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (hP : _root_.LinearPMap.IsReducing A P)
    (hQ : _root_.LinearPMap.IsReducing T Q)
    {gap : Real} (hgapPos : 0 < gap)
    (hgap : FormBoundedSylvesterGap
      (TauCeti.LinearPMap.reducingRestriction T Q hQ)
      (TauCeti.LinearPMap.reducingRestriction T Q.orthogonal hQ.orthogonal) gap) :
    (∀ R : P →L[K] E,
      (∀ p : P, ∀ hp : (p : E) ∈ T.domain,
        T (⟨(p : E), hp⟩) = A (⟨(p : E), by rw [← hdom]; exact hp⟩) + R p) ->
      N.Mem (Angle.directedSinTwoAngleOperator P Q) → N.Mem R ->
        gap * N.gaugeReal (Angle.directedSinTwoAngleOperator P Q) ≤ 2 * N.gaugeReal R) ∧
    (∀ Hop : E →L[K] E, Hop.IsSymmetric ->
      T = (Hop.toLinearMap +ᵥ A) ->
      N.Mem (Angle.sinTwoAngleOperator P Q) → N.Mem Hop ->
        gap * N.gaugeReal (Angle.sinTwoAngleOperator P Q) ≤ 2 * N.gaugeReal Hop) := by
  sorry

end

end DavisKahan1970

end TauCeti

end
