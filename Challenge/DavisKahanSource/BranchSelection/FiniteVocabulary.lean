/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

/-! # The finite spectral branch and the shifted blocks of its eigenvalue lists -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- The lower spectral branch reduces `T` and separates the two forms at the
endpoints of the gap. -/
structure IsSeparatedLowBranch (T : H →L[𝕜] H) (Q : Submodule 𝕜 H)
    (α δ : ℝ) : Prop where
  reducing : Q.IsReducing T
  low : ∀ x ∈ Q, RCLike.re ⟪T x, x⟫_𝕜 ≤ α * ‖x‖ ^ 2
  high : ∀ x ∈ Qᗮ, (α + δ) * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜

/-- The shifted upper block on `Pᗮ`, extended by zero on `P`. Under the form
bound its singular values at the block indices are its ordered eigenvalues. -/
abbrev upperShift (T : H →L[𝕜] H) (P : Submodule 𝕜 H)
    [P.HasOrthogonalProjection] (α : ℝ) : H →L[𝕜] H :=
  Pᗮ.starProjection ∘L (T - (α : 𝕜) • ContinuousLinearMap.id 𝕜 H) ∘L Pᗮ.starProjection

/-- The shifted lower block on `P`, extended by zero on `Pᗮ`. -/
abbrev lowerShift (T : H →L[𝕜] H) (P : Submodule 𝕜 H)
    [P.HasOrthogonalProjection] (α δ : ℝ) : H →L[𝕜] H :=
  P.starProjection ∘L (((α + δ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 H - T) ∘L P.starProjection

end DavisKahanStandalone
