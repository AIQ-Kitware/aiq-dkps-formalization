module

public import Challenge.DavisKahanSource.HeadlineTangent.Vocabulary
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing

/-! # The Section 2 tangent estimates -/

set_option warn.sorry false

public section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

noncomputable section

universe u v

section Ambientcomplex

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- S2-tan-theta. -/
theorem tanTheta_ambient_complex
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, u} ℂ)
    {A : E →ₗ.[ℂ] E}
    {U V : Submodule ℂ E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [CompleteSpace U]
    (D : UnboundedRitzPair A U)
    (hV : ReducingComplement A V)
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hupper : ∀ x : D.compression.domain, RCLike.re ⟪D.compression x, (x : U)⟫_ℂ ≤ alpha * ‖(x : U)‖ ^ 2)
    (hUnwanted : ∀ y ∈ Vᗮ, ∀ hy : y ∈ A.domain,
      (alpha + delta) * ‖y‖ ^ 2 ≤ RCLike.re ⟪A ⟨y, hy⟩, y⟫_ℂ)
    (hdefined : U.projectionGap V < 1)
    (hResidual : D.residual = Uᗮ.starProjection ∘L H ∘L U.subtypeL) :
    N.Mem (ambientTanAngle U V) → N.Mem H →
      delta * N.gaugeReal (ambientTanAngle U V) ≤ N.gaugeReal H := by
  sorry

end Ambientcomplex

section Ambientreal

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

variable {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- S2-tan-theta. -/
theorem tanTheta_ambient_real
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A : E →ₗ.[ℝ] E}
    (D : UnboundedRitzPair A U)
    (hV : ReducingComplement A V)
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H)
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hupper : ∀ x : D.compression.domain, ⟪D.compression x, (x : U)⟫_ℝ ≤ alpha * ‖(x : U)‖ ^ 2)
    (hUnwanted : ∀ y ∈ Vᗮ, ∀ hy : y ∈ A.domain,
      (alpha + delta) * ‖y‖ ^ 2 ≤ ⟪A ⟨y, hy⟩, y⟫_ℝ)
    (hdefined : U.projectionGap V < 1)
    (hResidual : D.residual = Uᗮ.starProjection ∘L H ∘L U.subtypeL) :
    N.Mem (ambientTanAngle U V) → N.Mem H →
      delta * N.gaugeReal (ambientTanAngle U V) ≤ N.gaugeReal H := by
  sorry

end Ambientreal

/-- S2-tan-theta, DK-6.3-thm. -/
theorem tanTheta_directed_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    {A : E →ₗ.[ℂ] E} {Z V : Submodule ℂ E}
    [Z.HasOrthogonalProjection] [V.HasOrthogonalProjection] [CompleteSpace Z]
    (D : UnboundedRitzPair A Z)
    (hV : ReducingComplement A V)
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hupper : ∀ x : D.compression.domain, RCLike.re ⟪D.compression x, (x : Z)⟫_ℂ ≤ alpha * ‖(x : Z)‖ ^ 2)
    (hUnwanted : ∀ y ∈ Vᗮ, ∀ hy : y ∈ A.domain,
      (alpha + delta) * ‖y‖ ^ 2 ≤ RCLike.re ⟪A ⟨y, hy⟩, y⟫_ℂ)
    (R : Z →L[ℂ] E) (hR : D.residual = R) :
    (∀ n, ((Vᗮ.starProjection ∘L Z.subtypeL).singularValue n : ℝ) < 1) ∧
      (N.Mem (directedTanAngle Z V) → N.Mem R →
        delta * N.gaugeReal (directedTanAngle Z V) ≤ N.gaugeReal R) := by
  sorry

/-- S2-tan-theta, DK-6.3-thm. -/
theorem tanTheta_directed_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A : E →ₗ.[ℝ] E} {Z V : Submodule ℝ E}
    [Z.HasOrthogonalProjection] [V.HasOrthogonalProjection] [CompleteSpace Z]
    (D : UnboundedRitzPair A Z)
    (hV : ReducingComplement A V)
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hupper : ∀ x : D.compression.domain, ⟪D.compression x, (x : Z)⟫_ℝ ≤ alpha * ‖(x : Z)‖ ^ 2)
    (hUnwanted : ∀ y ∈ Vᗮ, ∀ hy : y ∈ A.domain,
      (alpha + delta) * ‖y‖ ^ 2 ≤ RCLike.re ⟪A ⟨y, hy⟩, y⟫_ℝ)
    (R : Z →L[ℝ] E) (hR : D.residual = R) :
    (∀ n, ((Vᗮ.starProjection ∘L Z.subtypeL).singularValue n : ℝ) < 1) ∧
      (N.Mem (directedTanAngle Z V) → N.Mem R →
        delta * N.gaugeReal (directedTanAngle Z V) ≤ N.gaugeReal R) := by
  sorry


end

end DavisKahanStandalone

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection
attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

universe u v

/-- S2-tan-two-theta. The ambient tangent estimate for a gapped reducing splitting. -/
theorem tanTwoTheta_ambient_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    {A : E →ₗ.[ℂ] E} {B : E →L[ℂ] E} {a b : ℝ}
    {U : Submodule ℂ E} [U.HasOrthogonalProjection]
    (V : Submodule ℂ E) [V.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A) (hred : A.IsReducing U)
    (hBsa : IsSelfAdjoint B)
    (hB : IsOddFor U B)
    (hV : (B.toLinearMap +ᵥ A).IsReducing V)
    (hUa : ∀ x : A.domain, (x : E) ∈ U →
      RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ a * ‖(x : E)‖ ^ 2)
    (hUb : ∀ x : A.domain, (x : E) ∈ Uᗮ →
      b * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_ℂ)
    (hab : a < b) :
    (∀ t ∈ spectrum ℝ (ambientAngle U V), Real.cos (2 * t) ≠ 0) ∧
      (N.Mem (ambientAbsTanTwoAngle U V) → N.Mem B →
        (b - a) * N.gaugeReal (ambientAbsTanTwoAngle U V) ≤ 2 * N.gaugeReal B) := by
  sorry

/-- S2-tan-two-theta. The ambient tangent estimate for a gapped reducing splitting. -/
theorem tanTwoTheta_ambient_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A : E →ₗ.[ℝ] E} {B : E →L[ℝ] E} {a b : ℝ}
    {U : Submodule ℝ E} [U.HasOrthogonalProjection]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A) (hred : A.IsReducing U)
    (hBsa : IsSelfAdjoint B)
    (hB : IsOddFor U B)
    (hV : (B.toLinearMap +ᵥ A).IsReducing V)
    (hUa : ∀ x : A.domain, (x : E) ∈ U →
      ⟪A x, (x : E)⟫_ℝ ≤ a * ‖(x : E)‖ ^ 2)
    (hUb : ∀ x : A.domain, (x : E) ∈ Uᗮ →
      b * ‖(x : E)‖ ^ 2 ≤ ⟪A x, (x : E)⟫_ℝ)
    (hab : a < b) :
    (∀ t ∈ spectrum ℝ (ambientAngle U V), Real.cos (2 * t) ≠ 0) ∧
      (N.Mem (ambientAbsTanTwoAngle U V) → N.Mem B →
        (b - a) * N.gaugeReal (ambientAbsTanTwoAngle U V) ≤ 2 * N.gaugeReal B) := by
  sorry

/-- S2-tan-two-theta. The directed tangent estimate for a gapped reducing splitting. -/
theorem tanTwoTheta_directed_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    {A : E →ₗ.[ℂ] E} {B : E →L[ℂ] E} {a b : ℝ}
    {U : Submodule ℂ E} [U.HasOrthogonalProjection]
    (V : Submodule ℂ E) [V.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A) (hred : A.IsReducing U)
    (hB : IsOddFor U B)
    (hV : (B.toLinearMap +ᵥ A).IsReducing V)
    (hUa : ∀ x : A.domain, (x : E) ∈ U →
      RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ a * ‖(x : E)‖ ^ 2)
    (hUb : ∀ x : A.domain, (x : E) ∈ Uᗮ →
      b * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_ℂ)
    (hab : a < b) :
    (∀ n, ((sinTwoThetaBlock U V).singularValue n : ℝ) < 1) ∧
      (N.Mem (directedTanTwoAngle V U) → N.Mem (offDiagonalBlock U B) →
        (b - a) * N.gaugeReal (directedTanTwoAngle V U) ≤
          2 * N.gaugeReal (offDiagonalBlock U B)) := by
  sorry

/-- S2-tan-two-theta. The directed tangent estimate for a gapped reducing splitting. -/
theorem tanTwoTheta_directed_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A : E →ₗ.[ℝ] E} {B : E →L[ℝ] E} {a b : ℝ}
    {U : Submodule ℝ E} [U.HasOrthogonalProjection]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A) (hred : A.IsReducing U)
    (hB : IsOddFor U B)
    (hV : (B.toLinearMap +ᵥ A).IsReducing V)
    (hUa : ∀ x : A.domain, (x : E) ∈ U →
      ⟪A x, (x : E)⟫_ℝ ≤ a * ‖(x : E)‖ ^ 2)
    (hUb : ∀ x : A.domain, (x : E) ∈ Uᗮ →
      b * ‖(x : E)‖ ^ 2 ≤ ⟪A x, (x : E)⟫_ℝ)
    (hab : a < b) :
    (∀ n, ((sinTwoThetaBlock U V).singularValue n : ℝ) < 1) ∧
      (N.Mem (directedTanTwoAngle V U) → N.Mem (offDiagonalBlock U B) →
        (b - a) * N.gaugeReal (directedTanTwoAngle V U) ≤
          2 * N.gaugeReal (offDiagonalBlock U B)) := by
  sorry

end DavisKahanStandalone
