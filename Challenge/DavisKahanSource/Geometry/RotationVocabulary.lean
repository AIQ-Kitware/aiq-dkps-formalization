/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Acute.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Direct rotations and the crossed defect spaces -/

public section

namespace DavisKahanStandalone

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A direct rotation intertwines the projections, has nonnegative diagonal
quadratic forms and skew-adjoint off-diagonal blocks, and is unitary. -/
structure IsDirectRotation (U V : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (T : H →L[𝕜] H) : Prop where
  unitary_mem : T ∈ unitary (H →L[𝕜] H)
  intertwines : T * U.starProjection = V.starProjection * T
  source_compression_nonnegative :
    ∀ x : H, 0 ≤ RCLike.re ⟪x, (U.starProjection * T * U.starProjection) x⟫_𝕜
  complement_compression_nonnegative :
    ∀ x : H, 0 ≤ RCLike.re ⟪x, (Uᗮ.starProjection * T * Uᗮ.starProjection) x⟫_𝕜
  crossed_blocks : Uᗮ.starProjection * T * U.starProjection =
    -star (U.starProjection * T * Uᗮ.starProjection)

/-- The crossed intersections have equal Hilbert dimension. -/
@[expose] def CrossedDefectsEquivalent (U V : Submodule 𝕜 H) : Prop :=
  Nonempty ((U ⊓ Vᗮ : Submodule 𝕜 H) ≃ₗᵢ[𝕜] (Uᗮ ⊓ V : Submodule 𝕜 H))

/-- The ordered product of the reflections in the target and source subspaces. -/
noncomputable abbrev reflectionProduct (U V : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] : H →L[𝕜] H :=
  (V.reflection : H →L[𝕜] H) * (U.reflection : H →L[𝕜] H)

/-- The image of `V` under reflection in `U`. -/
noncomputable abbrev reflectedSubspace (U V : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] : Submodule 𝕜 H :=
  V.map U.reflection.toLinearEquiv.toLinearMap

/-- A principal unitary square root has spectrum in the closed right half-plane. -/
structure IsPrincipalUnitarySquareRoot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A T : E →L[ℂ] E) : Prop where
  unitary_mem : T ∈ unitary (E →L[ℂ] E)
  square_eq : T * T = A
  spectrum_right_half_plane : ∀ z ∈ spectrum ℂ T, 0 ≤ z.re

/-- For a real orthogonal square root, the principal-branch condition is
positivity of the Hermitian part. -/
structure IsRealPrincipalUnitarySquareRoot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A T : E →L[ℝ] E) : Prop where
  unitary_mem : T ∈ unitary (E →L[ℝ] E)
  square_eq : T * T = A
  hermitian_part_positive : (T + star T).IsPositive

end DavisKahanStandalone
