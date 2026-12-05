/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Challenge.DavisKahanSource.AngleVocabulary
public import Challenge.DavisKahanSource.HeadlineSine.Vocabulary
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-! # Operator tangents and unbounded Ritz data -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- The Ritz compression is self-adjoint on the trial subspace. The bounded
residual lies in its orthogonal complement. Their sum is the ambient action
on the domain of the compression. -/
structure UnboundedRitzPair (A : E →ₗ.[𝕜] E) (U : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [CompleteSpace U] where
  compression : U →ₗ.[𝕜] U
  selfAdjoint : IsSelfAdjoint compression
  residual : U →L[𝕜] E
  residual_orthogonal : ∀ x y : U, ⟪residual x, (y : E)⟫_𝕜 = 0
  mapsDomain : ∀ x : compression.domain, (((x : U) : E)) ∈ A.domain
  action_eq : ∀ x : compression.domain,
    ((compression x : U) : E) + residual (x : U) = A ⟨((x : U) : E), mapsDomain x⟩

/-- The complementary projection preserves the domain and commutes with `A`. -/
structure ReducingComplement (A : E →ₗ.[𝕜] E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] : Prop where
  mapsDomain : ∀ x : A.domain, Vᗮ.starProjection (x : E) ∈ A.domain
  commutes : ∀ x : A.domain,
    Vᗮ.starProjection (A x) = A ⟨Vᗮ.starProjection (x : E), mapsDomain x⟩

variable [CompleteSpace E]
variable (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The ambient angle is the arcsine of the modulus of the projection difference. -/
@[expose] def ambientAngle : E →L[𝕜] E :=
  cfc Real.arcsin (Submodule.sinAngleOperator U V)

/-- The ambient tangent is the tangent of the operator angle. -/
@[expose] def ambientTanAngle : E →L[𝕜] E :=
  cfc Real.tan (ambientAngle U V)

/-- The absolute tangent of twice the ambient angle. -/
@[expose] def ambientAbsTanTwoAngle : E →L[𝕜] E :=
  cfc (fun t : ℝ => |Real.tan (2 * t)|) (ambientAngle U V)

/-- The directed tangent on the trial subspace, extended by zero. -/
@[expose] def directedTanAngle : E →L[𝕜] E :=
  cfc Real.tan (cfc Real.arcsin (directedSinAngle U V))

/-- The directed double-angle tangent on the trial subspace, extended by zero. -/
@[expose] def directedTanTwoAngle : E →L[𝕜] E :=
  cfc (fun t : ℝ => Real.tan (2 * t)) (cfc Real.arcsin (directedSinAngle U V))

/-- The perturbation exchanges the two summands of the splitting. -/
@[expose] def IsOddFor (B : E →L[𝕜] E) : Prop :=
  (∀ x ∈ U, B x ∈ Uᗮ) ∧ ∀ x ∈ Uᗮ, B x ∈ U

/-- The overlap block measuring the sine of twice the directed angle. -/
@[expose] def sinTwoThetaBlock : E →L[𝕜] E :=
  U.starProjection ∘L (Uᗮ.map (V.reflection.toLinearEquiv : E →ₗ[𝕜] E)).starProjection

/-- The off-diagonal compression of the perturbation from `U` to `Uᗮ`. -/
@[expose] def offDiagonalBlock [CompleteSpace U] [CompleteSpace Uᗮ]
    (B : E →L[𝕜] E) : U →L[𝕜] Uᗮ :=
  Uᗮ.subtypeL.adjoint ∘L B ∘L U.subtypeL

end DavisKahanStandalone
