module

public import DavisKahan.Sources.DavisKahan1970.SinTwoThetaDirectedRCLike
public import DavisKahan.Sources.DavisKahan1970.SineTheta.PresentationVocabulary
public import DavisKahan.Sources.DavisKahan1970.SineThetaSourceInventory

/-! Independent statements for the Davis–Kahan 1970 source results. -/

public section

set_option warn.sorry false

section

open TauCeti.DavisKahan.Sylvester

namespace TauCeti

namespace DavisKahan1970

open TauCeti.DavisKahanExt

open TauCeti.DavisKahan.ExactSinTheta

open scoped InnerProductSpace

noncomputable section

universe u v

open TauCeti.DavisKahan

variable {𝕜 : Type u} [RCLike 𝕜]

variable {E F G H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- S2-sin-theta. -/
theorem sinTheta_unbounded_formGap_whereDefinedUIN_rclike
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜)
    (A : E →ₗ.[𝕜] E) (A₀ : F →ₗ.[𝕜] F) (Λ₁ : G →ₗ.[𝕜] G)
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E) (F₁ : G →L[𝕜] E) (R : F →L[𝕜] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidual A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : FormBoundedSylvesterGap A₀ Λ₁ δ) :
    N.Mem (sourceDirectedSinThetaOperator E₀ F₀) →
    N.Mem R →
      δ * N.gaugeReal (sourceDirectedSinThetaOperator E₀ F₀) ≤
        N.gaugeReal R := by
  sorry

end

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
