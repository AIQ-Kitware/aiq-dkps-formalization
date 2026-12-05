/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Challenge.DavisKahanSource.Geometry.AngleVocabulary
public import Challenge.DavisKahanSource.HeadlineSine.Vocabulary
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Topology.Algebra.Module.LinearPMap.Sylvester

/-! # Principal angles, positive direct rotations, and compatible Banach-space norms -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

section Hilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The diagonal blocks of the source's direct rotation are positive operators. -/
structure IsPositiveDirectRotation (D : H →L[𝕜] H) : Prop where
  unitary_mem : D ∈ unitary (H →L[𝕜] H)
  intertwines : D * U.starProjection = V.starProjection * D
  source_compression_positive : (U.starProjection * D * U.starProjection).IsPositive
  complement_compression_positive : (Uᗮ.starProjection * D * Uᗮ.starProjection).IsPositive
  crossed_blocks : Uᗮ.starProjection * D * U.starProjection =
    -star (U.starProjection * D * Uᗮ.starProjection)

/-- Principal sines, given by the singular values of the directed sine block. -/
noncomputable abbrev principalSine (n : ℕ) : ℝ :=
  ((principalSineBlock U V).singularValue n : ℝ)

/-- The principal angles in the first quadrant, in decreasing order. -/
noncomputable abbrev principalAngle (n : ℕ) : ℝ :=
  Real.arcsin (principalSine U V n)

end Hilbert

section Banach

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A norm on bounded operators from `X` to `Y` that is contractive under
composition with operator-norm contractions on either side. -/
structure CompatibleCrossOperatorNorm where
  toFun : (X →L[𝕜] Y) → ℝ
  nonneg : ∀ T, 0 ≤ toFun T
  eq_zero : ∀ T, toFun T = 0 → T = 0
  smul : ∀ (c : 𝕜) T, toFun (c • T) = ‖c‖ * toFun T
  triangle : ∀ S T, toFun (S + T) ≤ toFun S + toFun T
  compatible : ∀ (L : Y →L[𝕜] Y) (T : X →L[𝕜] Y) (R : X →L[𝕜] X),
    ‖L‖ ≤ 1 → ‖R‖ ≤ 1 → toFun (L ∘L T ∘L R) ≤ toFun T

instance : CoeFun (CompatibleCrossOperatorNorm (𝕜 := 𝕜) (X := X) (Y := Y))
    (fun _ => (X →L[𝕜] Y) → ℝ) :=
  ⟨CompatibleCrossOperatorNorm.toFun⟩

end Banach

end DavisKahanStandalone
