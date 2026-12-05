/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Challenge.DavisKahanSource.HeadlineTangent.Vocabulary
public import Challenge.DavisKahanSource.Geometry.RotationVocabulary
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.InnerProductSpace.Projection.Acute.Basic

/-! # The operator angle and the rotation on the crossed intersections -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

abbrev sourceDefect (U V : Submodule 𝕜 H) : Submodule 𝕜 H := U ⊓ Vᗮ
abbrev targetDefect (U V : Submodule 𝕜 H) : Submodule 𝕜 H := Uᗮ ⊓ V

variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The complementary projection restricted to the source subspace. Its
singular values are the principal sines. -/
@[expose] def principalSineBlock : U →L[𝕜] H := Vᗮ.starProjection ∘L U.subtypeL

/-- The polar factor of `Q P + (I − Q)(I − P)` on the regular part, with the
chosen isometry and its negative inverse on the two crossed intersections. -/
@[expose] def completedDirectRotation
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V) : H →L[𝕜] H :=
  let regular := (V.starProjection * U.starProjection +
    Vᗮ.starProjection * Uᗮ.starProjection).polarFactor
  let forward := (targetDefect U V).subtypeL ∘L J.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (sourceDefect U V).orthogonalProjectionOnto
  let backward := (sourceDefect U V).subtypeL ∘L J.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (targetDefect U V).orthogonalProjectionOnto
  regular + (forward - backward)

/-- The partial polar isometry in `W − cos Θ`, zero on the zero-angle space. -/
@[expose] def completedQuarterTurn
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V) : H →L[𝕜] H :=
  (completedDirectRotation U V J - cfc Real.cos (ambientAngle U V)).polarFactor

/-- Reversing the pair switches the crossed intersections and inverts the isometry. -/
@[expose] def reverseDefectIsometry
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V) :
    sourceDefect V U ≃ₗᵢ[𝕜] targetDefect V U :=
  ((LinearIsometryEquiv.ofEq _ _ (by simp only [sourceDefect, targetDefect, inf_comm])).trans
    J.symm).trans (LinearIsometryEquiv.ofEq _ _ (by
      simp only [sourceDefect, targetDefect, inf_comm]))

/-- The three conditions of Proposition 3.5 on a reducing subspace with fixed cosine. -/
@[expose] def IsFixedCosineReducingSubspace (M : Submodule 𝕜 H) (c : ℝ) : Prop :=
  M.IsReducing U.starProjection ∧ M.IsReducing V.starProjection ∧
    (∀ x : H, x ∈ M → x ∈ U → ‖V.starProjection x‖ = c * ‖x‖) ∧
    (∀ x : H, x ∈ M → x ∈ Uᗮ → ‖Vᗮ.starProjection x‖ = c * ‖x‖)

end DavisKahanStandalone
