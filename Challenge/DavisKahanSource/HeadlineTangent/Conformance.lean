module

public import DavisKahan.Sources.DavisKahan1970.DirectedTrigonometricPresentation
public import DavisKahan.Sources.DavisKahan1970.Ideals.WhereDefinedNormTransfer

/-! Independent statements for the Davis–Kahan 1970 source results. -/

public section

set_option warn.sorry false

section

namespace TauCeti.DavisKahan1970

open TauCeti TauCeti.DavisKahan TauCeti.DavisKahan.ExactSinTheta

open TauCeti.DavisKahan.Angle TauCeti.DavisKahan.Sylvester

open TauCeti.DavisKahan.TanTheta

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

noncomputable section

universe u v

section Ambientcomplex

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- S2-tan-theta. -/
theorem tanTheta_ambient_unboundedRitz_definedTangent_whereDefinedUIN_complex
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, u} ℂ)
    {A : E →ₗ.[ℂ] E}
    {U V : Submodule ℂ E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] [CompleteSpace U]
    (D : DavisKahan.UnboundedRitzPair A U)
    (hV : DavisKahan.ReducingComplement A V)
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H)
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hupper : TauCeti.LinearPMap.SemiboundedAbove D.trial.compression alpha)
    (hUnwanted : ∀ y ∈ Vᗮ, ∀ hy : y ∈ A.domain,
      (alpha + delta) * ‖y‖ ^ 2 ≤ RCLike.re ⟪A ⟨y, hy⟩, y⟫_ℂ)
    (hdefined : HasDefinedAmbientTangent U V)
    (hResidual : D.trial.residual = Uᗮ.starProjection ∘L H ∘L U.subtypeL) :
    N.Mem (tanAngleOperatorC U V) → N.Mem H →
      delta * N.gaugeReal (tanAngleOperatorC U V) ≤ N.gaugeReal H := by
  sorry

end Ambientcomplex

section Ambientreal

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

variable {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- S2-tan-theta. -/
theorem tanTheta_ambient_unboundedRitz_definedTangent_whereDefinedUIN_real
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A : E →ₗ.[ℝ] E}
    (D : DavisKahan.UnboundedRitzPair A U)
    (hV : DavisKahan.ReducingComplement A V)
    (H : E →L[ℝ] E) (hH : IsSelfAdjoint H)
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hupper : TauCeti.LinearPMap.SemiboundedAbove D.trial.compression alpha)
    (hUnwanted : ∀ y ∈ Vᗮ, ∀ hy : y ∈ A.domain,
      (alpha + delta) * ‖y‖ ^ 2 ≤ ⟪A ⟨y, hy⟩, y⟫_ℝ)
    (hdefined : HasDefinedAmbientTangentReal U V)
    (hResidual : D.trial.residual = Uᗮ.starProjection ∘L H ∘L U.subtypeL) :
    N.Mem (tanAngleOperatorR U V) → N.Mem H →
      delta * N.gaugeReal (tanAngleOperatorR U V) ≤ N.gaugeReal H := by
  sorry

end Ambientreal

/-- S2-tan-theta, DK-6.3-thm. -/
theorem tanTheta_directed_unboundedRitz_presentation_whereDefinedUIN_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    {A : E →ₗ.[ℂ] E} {Z V : Submodule ℂ E}
    [Z.HasOrthogonalProjection] [V.HasOrthogonalProjection] [CompleteSpace Z]
    (D : DavisKahan.UnboundedRitzPair A Z)
    (hV : DavisKahan.ReducingComplement A V)
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hupper : TauCeti.LinearPMap.SemiboundedAbove D.trial.compression alpha)
    (hUnwanted : ∀ y ∈ Vᗮ, ∀ hy : y ∈ A.domain,
      (alpha + delta) * ‖y‖ ^ 2 ≤ RCLike.re ⟪A ⟨y, hy⟩, y⟫_ℂ)
    (R : Z →L[ℂ] E) (hR : D.trial.residual = R) :
    (∀ n, ((TanTheta.directedSineBlock Z V).singularValue n : ℝ) < 1) ∧
      N.ScaledGaugeLEWhereDefined delta (sourceDirectedTanThetaOperator Z V) R := by
  sorry

/-- S2-tan-theta, DK-6.3-thm. -/
theorem tanTheta_directed_unboundedRitz_presentation_whereDefinedUIN_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A : E →ₗ.[ℝ] E} {Z V : Submodule ℝ E}
    [Z.HasOrthogonalProjection] [V.HasOrthogonalProjection] [CompleteSpace Z]
    (D : DavisKahan.UnboundedRitzPair A Z)
    (hV : DavisKahan.ReducingComplement A V)
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hupper : TauCeti.LinearPMap.SemiboundedAbove D.trial.compression alpha)
    (hUnwanted : ∀ y ∈ Vᗮ, ∀ hy : y ∈ A.domain,
      (alpha + delta) * ‖y‖ ^ 2 ≤ RCLike.re ⟪A ⟨y, hy⟩, y⟫_ℝ)
    (R : Z →L[ℝ] E) (hR : D.trial.residual = R) :
    (∀ n, ((TanTheta.directedSineBlock Z V).singularValue n : ℝ) < 1) ∧
      N.ScaledGaugeLEWhereDefined delta (sourceDirectedTanThetaOperator Z V) R := by
  sorry

end

end TauCeti.DavisKahan1970

end

section

namespace TauCeti.DavisKahan1970

open TauCeti TauCeti.DavisKahan TauCeti.DavisKahan.ExactSinTheta

open TauCeti.DavisKahan.Angle TauCeti.DavisKahan.Sylvester

open TauCeti.RealComplexification TauCeti.DavisKahan.Foundation.RealComplexification

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

noncomputable section

universe u v

section ambientcomplex

variable {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G]

/-- S2-tan-two-theta. -/
theorem tanTwoTheta_ambient_unbounded_whereDefinedUIN_complex
    [TopologicalSpace.SeparableSpace G]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, u} ℂ)
    {A : G →ₗ.[ℂ] G} {B : G →L[ℂ] G} {a b c : ℝ}
    (V : Submodule ℂ G) [V.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A)
    (hBsa : IsSelfAdjoint B)
    (hB : TauCeti.IsOddFor
      (((A.spectralPVM hA).proj (Set.Iic c) measurableSet_Iic).range) B)
    (hV : DavisKahan.ReflectionIntertwines A B V)
    (hUa : ∀ x : A.domain,
      (x : G) ∈ ((A.spectralPVM hA).proj (Set.Iic c) measurableSet_Iic).range →
      RCLike.re ⟪A x, (x : G)⟫_ℂ ≤ a * ‖(x : G)‖ ^ 2)
    (hUb : ∀ x : A.domain,
      (x : G) ∈
        (((A.spectralPVM hA).proj (Set.Iic c) measurableSet_Iic).range)ᗮ →
      b * ‖(x : G)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : G)⟫_ℂ)
    (hab : a < b) :
    (∀ t ∈ spectrum ℝ (TauCeti.DavisKahan.Angle.angleOperatorC
        (((A.spectralPVM hA).proj (Set.Iic c) measurableSet_Iic).range) V),
        Real.cos (2 * t) ≠ 0) ∧
      (N.Mem (TauCeti.DavisKahan.Angle.absTanTwoAngleOperatorC
        (((A.spectralPVM hA).proj (Set.Iic c) measurableSet_Iic).range) V) → N.Mem B →
      (b - a) * N.gaugeReal (TauCeti.DavisKahan.Angle.absTanTwoAngleOperatorC
        (((A.spectralPVM hA).proj (Set.Iic c) measurableSet_Iic).range) V) ≤
        2 * N.gaugeReal B) := by
  sorry

end ambientcomplex

section ambientreal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- S2-tan-two-theta. -/
theorem tanTwoTheta_ambient_unbounded_whereDefinedUIN_real
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, u} ℝ)
    {A : E →ₗ.[ℝ] E} {B : E →L[ℝ] E} {a b c : ℝ}
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (hA : _root_.IsSelfAdjoint A)
    (hBsa : IsSelfAdjoint B)
    (hB : TauCeti.IsOddFor
      (TauCeti.LinearPMap.realSpecRange hA (Set.Iic c) measurableSet_Iic) B)
    (hV : DavisKahan.ReflectionIntertwines A B V)
    (hUa : ∀ x : A.domain,
      (x : E) ∈ TauCeti.LinearPMap.realSpecRange hA (Set.Iic c) measurableSet_Iic →
      ⟪A x, (x : E)⟫_ℝ ≤ a * ‖(x : E)‖ ^ 2)
    (hUb : ∀ x : A.domain,
      (x : E) ∈
        (TauCeti.LinearPMap.realSpecRange hA (Set.Iic c) measurableSet_Iic)ᗮ →
      b * ‖(x : E)‖ ^ 2 ≤ ⟪A x, (x : E)⟫_ℝ)
    (hab : a < b) :
    (∀ t ∈ spectrum ℝ (TauCeti.DavisKahan.Angle.angleOperatorR
        (TauCeti.LinearPMap.realSpecRange hA (Set.Iic c) measurableSet_Iic) V),
        Real.cos (2 * t) ≠ 0) ∧
      (N.Mem (TauCeti.DavisKahan.Angle.absTanTwoAngleOperatorR
        (TauCeti.LinearPMap.realSpecRange hA (Set.Iic c) measurableSet_Iic) V) → N.Mem B →
      (b - a) * N.gaugeReal (TauCeti.DavisKahan.Angle.absTanTwoAngleOperatorR
        (TauCeti.LinearPMap.realSpecRange hA (Set.Iic c) measurableSet_Iic) V) ≤
        2 * N.gaugeReal B) := by
  sorry

end ambientreal

/-- S2-tan-two-theta. -/
theorem tanTwoTheta_directed_unboundedResidual_presentation_whereDefinedUIN_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    {A : E →ₗ.[ℂ] E} {B : E →L[ℂ] E} {a b : ℝ}
    {U : Submodule ℂ E} [U.HasOrthogonalProjection]
    (V : Submodule ℂ E) [V.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A) (hred : _root_.LinearPMap.IsReducing A U)
    (hB : TauCeti.IsOddFor U B)
    (hV : _root_.LinearPMap.IsReducing (B.toLinearMap +ᵥ A) V)
    (hUa : ∀ x : A.domain, (x : E) ∈ U →
      RCLike.re ⟪A x, (x : E)⟫_ℂ ≤ a * ‖(x : E)‖ ^ 2)
    (hUb : ∀ x : A.domain, (x : E) ∈ Uᗮ →
      b * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_ℂ)
    (hab : a < b) :
    (∀ n, ((DavisKahan.sinTwoThetaIdealBlock U V).singularValue n : ℝ) < 1) ∧
      (N.Mem (sourceDirectedTanTwoThetaOperator V U) →
        N.Mem (blockCompression Uᗮ U B) →
        (b - a) * N.gaugeReal (sourceDirectedTanTwoThetaOperator V U) ≤
          2 * N.gaugeReal (blockCompression Uᗮ U B)) := by
  sorry

/-- S2-tan-two-theta. -/
theorem tanTwoTheta_directed_unboundedResidual_presentation_whereDefinedUIN_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A : E →ₗ.[ℝ] E} {B : E →L[ℝ] E} {a b : ℝ}
    {U : Submodule ℝ E} [U.HasOrthogonalProjection]
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A) (hred : _root_.LinearPMap.IsReducing A U)
    (hB : TauCeti.IsOddFor U B)
    (hV : _root_.LinearPMap.IsReducing (B.toLinearMap +ᵥ A) V)
    (hUa : ∀ x : A.domain, (x : E) ∈ U →
      RCLike.re ⟪A x, (x : E)⟫_ℝ ≤ a * ‖(x : E)‖ ^ 2)
    (hUb : ∀ x : A.domain, (x : E) ∈ Uᗮ →
      b * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_ℝ)
    (hab : a < b) :
    (∀ n, ((DavisKahan.sinTwoThetaIdealBlock U V).singularValue n : ℝ) < 1) ∧
      (N.Mem (sourceDirectedTanTwoThetaOperator V U) →
        N.Mem (blockCompression Uᗮ U B) →
        (b - a) * N.gaugeReal (sourceDirectedTanTwoThetaOperator V U) ≤
          2 * N.gaugeReal (blockCompression Uᗮ U B)) := by
  sorry

end

end TauCeti.DavisKahan1970

end
