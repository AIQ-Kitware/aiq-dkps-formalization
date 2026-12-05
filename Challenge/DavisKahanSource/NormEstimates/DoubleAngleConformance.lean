module

public import Challenge.DavisKahanSource.AngleVocabulary
public import Challenge.DavisKahanSource.HeadlineSine.Vocabulary
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-! # S2-sin-two-theta in Mathlib and Tau Ceti vocabulary -/

set_option warn.sorry false

public section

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
  sorry

end DavisKahanStandalone
