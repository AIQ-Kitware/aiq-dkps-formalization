/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-5.6 Thinking, Claude Opus 5
-/

module

public import DavisKahan.Geometry.Halmos.CompactClassification

/-! The compact angle list in Corollary 3.1. -/

public section

namespace TauCeti.DavisKahan1970

open TauCeti.DavisKahan

variable {𝕜 : Type*} [RCLike 𝕜]
variable {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁] [CompleteSpace K₁]

/-- **The source's angle list**: the principal angles themselves, counted with
multiplicity, recovered from the eigenvalue list of the sine-square block by
`θ = arcsin √(sin²θ)`. -/
@[expose] noncomputable def compactAngleList (A : K₁ →L[𝕜] K₁) : ℕ → ℝ :=
  fun n => Real.arcsin (Real.sqrt (compactAngleEigenvalueList A n))

end TauCeti.DavisKahan1970
