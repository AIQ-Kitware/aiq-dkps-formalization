/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-5.6 Thinking, Claude Opus 5
-/
module

public import DavisKahan.Geometry.Halmos.GenericReconstruction
public import ForTauCeti.Analysis.InnerProductSpace.RealContinuousFunctionalCalculus
public import ForTauCeti.Analysis.RCLike.ScalarTransportFunctionalCalculus

/-! The angle operator on the generic part in Theorem 3.1. -/

public section

namespace TauCeti.DavisKahan1970

open TauCeti.DavisKahan
open scoped InnerProductSpace

attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower
  ContinuousLinearMap.instStarOrderedRingRCLike

section

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable (U₁ V₁ : Submodule ℂ H₁) [U₁.HasOrthogonalProjection] [V₁.HasOrthogonalProjection]

/-- **The source's angle operator on the generic part.**

`Θ` itself, not `cos²Θ`: the functional calculus of `t ↦ arccos √t` applied to
Halmos's cosine block.  Its spectrum lies in `[0, π/2]`, and applying `t ↦ cos²t`
recovers `genericCosineBlock`. -/
@[expose] noncomputable def genericAngleBlock : genericLeftHalf U₁ V₁ →L[ℂ] genericLeftHalf U₁ V₁ :=
  cfc (fun t : ℝ => Real.arccos (Real.sqrt t)) (genericCosineBlock U₁ V₁)

end

section

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable (U₁ V₁ : Submodule ℝ H₁) [U₁.HasOrthogonalProjection] [V₁.HasOrthogonalProjection]

/-- **The source's angle operator on the generic part, over a real Hilbert
space.**  `Θ` itself, not `cos²Θ`. -/
@[expose] noncomputable def genericAngleBlockReal :
    genericLeftHalf U₁ V₁ →L[ℝ] genericLeftHalf U₁ V₁ :=
  cfc (fun t : ℝ => Real.arccos (Real.sqrt t)) (genericCosineBlock U₁ V₁)

end

end TauCeti.DavisKahan1970
