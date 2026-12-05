/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.AngleOperator
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-! # Ambient and directed angles between closed subspaces -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

variable (P Q : Submodule 𝕜 E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

/-- The ambient `sin 2Θ`: the modulus of the difference of the projections onto
the reflected source subspace `J_Q P` and the source subspace `P`. -/
@[expose] def ambientSinTwoAngle : E →L[𝕜] E :=
  ((P.map (Q.reflection.toLinearEquiv : E →ₗ[𝕜] E)).starProjection - P.starProjection).modulus

/-- The directed sine is the modulus of the complementary-projection block,
extended by zero on the orthogonal complement of the source subspace. -/
@[expose] def directedSinAngle : E →L[𝕜] E :=
  (Qᗮ.starProjection ∘L P.starProjection).modulus

/-- The directed cosine is the modulus of the projection block from the source to the target. -/
@[expose] def directedCosAngle : E →L[𝕜] E :=
  (Q.starProjection ∘L P.starProjection).modulus

/-- The directed double-angle sine is twice the product of the directed sine and cosine. -/
@[expose] def directedSinTwoAngle : E →L[𝕜] E :=
  (2 : ℝ) • (directedSinAngle P Q * directedCosAngle P Q)

end DavisKahanStandalone
