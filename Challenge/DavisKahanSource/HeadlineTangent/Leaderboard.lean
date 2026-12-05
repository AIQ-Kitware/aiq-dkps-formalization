module

public import Challenge.DavisKahanSource.HeadlineTangent.Vocabulary
public import Challenge.DavisKahanSource.HeadlineSine.Leaderboard
public import DavisKahan.Geometry.Angle.TangentOperatorGeneric
public import DavisKahan.Sources.DavisKahan1970.TanThetaWhereDefinedNorms
public import DavisKahan.Sources.DavisKahan1970.TanTwoThetaWhereDefinedNorms

/-! # Solutions to the Section 2 tangent estimates -/

public section

namespace DavisKahanStandalone

open scoped InnerProductSpace

section Bridges

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {A : E →ₗ.[𝕜] E} {U V : Submodule 𝕜 E}
variable [U.HasOrthogonalProjection] [CompleteSpace U] [V.HasOrthogonalProjection]

@[expose] def UnboundedRitzPair.toSource (D : UnboundedRitzPair A U) :
    TauCeti.DavisKahan.UnboundedRitzPair A U :=
  ⟨⟨D.compression, D.selfAdjoint, D.residual, D.residual_orthogonal⟩,
    D.mapsDomain, D.action_eq⟩

theorem ReducingComplement.toSource (h : ReducingComplement A V) :
    TauCeti.DavisKahan.ReducingComplement A V :=
  ⟨h.mapsDomain, h.commutes⟩

end Bridges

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
  have hdefinedSource :=
    (TauCeti.DavisKahan1970.hasDefinedAmbientTangent_iff_norm_sinAngleOperatorC_lt_one U V).2
      (by rwa [TauCeti.DavisKahan.Angle.norm_sinAngleOperatorC])
  have htan : ambientTanAngle U V = TauCeti.DavisKahan.Angle.tanAngleOperatorC U V := by
    change TauCeti.DavisKahan.Angle.tanAngleOperator U V = _
    exact TauCeti.DavisKahan.Angle.tanAngleOperator_complex U V
  rw [htan]
  exact TauCeti.DavisKahan1970.tanTheta_ambient_unboundedRitz_definedTangent_whereDefinedUIN_complex
    N.toSource D.toSource hV.toSource H hH hdelta
    ((TauCeti.LinearPMap.semiboundedAbove_iff _ _).2 hupper) hUnwanted hdefinedSource hResidual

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
  have hdefinedSource :=
    (TauCeti.DavisKahan1970.hasDefinedAmbientTangentReal_iff_norm_sinAngleOperatorR_lt_one U V).2
      (by rwa [TauCeti.DavisKahan.Angle.norm_sinAngleOperatorR])
  have htan : ambientTanAngle U V = TauCeti.DavisKahan.Angle.tanAngleOperatorR U V := by
    change TauCeti.DavisKahan.Angle.tanAngleOperator U V = _
    exact TauCeti.DavisKahan.Angle.tanAngleOperator_real U V hdefined
  rw [htan]
  exact TauCeti.DavisKahan1970.tanTheta_ambient_unboundedRitz_definedTangent_whereDefinedUIN_real
    N.toSource D.toSource hV.toSource H hH hdelta
    ((TauCeti.LinearPMap.semiboundedAbove_iff _ _).2 hupper) hUnwanted hdefinedSource hResidual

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
  exact TauCeti.DavisKahan1970.tanTheta_directed_unboundedRitz_presentation_whereDefinedUIN_complex
    N.toSource D.toSource hV.toSource hdelta
    ((TauCeti.LinearPMap.semiboundedAbove_iff _ _).2 hupper) hUnwanted R hR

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
  exact TauCeti.DavisKahan1970.tanTheta_directed_unboundedRitz_presentation_whereDefinedUIN_real
    N.toSource D.toSource hV.toSource hdelta
    ((TauCeti.LinearPMap.semiboundedAbove_iff _ _).2 hupper) hUnwanted R hR


end

end DavisKahanStandalone

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection
attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

universe u v

private theorem tanTwoTheta_ambient_generic
    {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜)
    {A : E →ₗ.[𝕜] E} {B : E →L[𝕜] E} {a b : ℝ}
    {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection]
    (hA : IsSelfAdjoint A) (hred : A.IsReducing U)
    (hBsa : IsSelfAdjoint B)
    (hB : IsOddFor U B)
    (hV : (B.toLinearMap +ᵥ A).IsReducing V)
    (hUa : ∀ x : A.domain, (x : E) ∈ U →
      RCLike.re ⟪A x, (x : E)⟫_𝕜 ≤ a * ‖(x : E)‖ ^ 2)
    (hUb : ∀ x : A.domain, (x : E) ∈ Uᗮ →
      b * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
    (hab : a < b) :
    (∀ t ∈ spectrum ℝ (ambientAngle U V), Real.cos (2 * t) ≠ 0) ∧
      (N.Mem (ambientAbsTanTwoAngle U V) → N.Mem B →
        (b - a) * N.gaugeReal (ambientAbsTanTwoAngle U V) ≤ 2 * N.gaugeReal B) := by
  let get (M : TauCeti.DavisKahan.ExactSinTheta.SymmetricNormingFunction) :=
    TauCeti.DavisKahan1970.tanTwoTheta_ambient_unbounded_reducing_symmetricNorming_rclike
      M V hA hred hBsa hB hV hUa hUb hab
  have hpole := (get (TauCeti.DavisKahan.ExactSinTheta.kyFanNormingFunction 1 one_pos)
    (TauCeti.DavisKahan.ExactSinTheta.kyFanNormingFunction_mem 1 one_pos B)).1
  refine ⟨hpole, ?_⟩
  exact TauCeti.DavisKahan1970.whereDefinedUIN_of_symmetricNorming_mul
    N.toSource (sub_pos.mpr hab) two_pos fun M hM => (get M hM).2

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
  have h := tanTwoTheta_ambient_generic N V hA hred hBsa hB hV hUa hUb hab
  have halg : ContinuousLinearMap.realAlgebra (𝕜 := ℂ) (E := E) =
      (ContinuousLinearMap.algebra : Algebra ℝ (E →L[ℂ] E)) :=
    ContinuousLinearMap.realAlgebra_eq_of_isScalarTower _ inferInstance
  rw [halg] at h
  exact h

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
  have h := tanTwoTheta_ambient_generic N V hA hred hBsa hB hV hUa hUb hab
  have halg : ContinuousLinearMap.realAlgebra (𝕜 := ℝ) (E := E) =
      (ContinuousLinearMap.algebra : Algebra ℝ (E →L[ℝ] E)) :=
    ContinuousLinearMap.realAlgebra_eq_of_isScalarTower _ inferInstance
  rw [halg] at h
  exact h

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
  exact TauCeti.DavisKahan1970.tanTwoTheta_directed_unboundedResidual_presentation_whereDefinedUIN_complex
    N.toSource V hA hred hB hV hUa hUb hab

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
  exact TauCeti.DavisKahan1970.tanTwoTheta_directed_unboundedResidual_presentation_whereDefinedUIN_real
    N.toSource V hA hred hB hV hUa hUb hab

end DavisKahanStandalone

#print axioms DavisKahanStandalone.tanTwoTheta_ambient_complex
#print axioms DavisKahanStandalone.tanTwoTheta_ambient_real
#print axioms DavisKahanStandalone.tanTwoTheta_directed_complex
#print axioms DavisKahanStandalone.tanTwoTheta_directed_real
