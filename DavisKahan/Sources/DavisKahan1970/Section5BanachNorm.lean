/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-5.6 Thinking
-/

module

public import ForTauCeti.Analysis.Normed.Operator.PartialSylvesterBoundedInverse

/-! The compatible cross-space norm in Theorem 5.1. -/

public section

namespace TauCeti.DavisKahan1970

universe u v

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A norm on cross-space bounded operators compatible with contractions on
both sides, as required in Davis--Kahan Theorem 5.1. -/
structure CompatibleCrossOperatorNorm where
  toFun : (X →L[𝕜] Y) → ℝ
  nonneg : ∀ T, 0 ≤ toFun T
  eq_zero : ∀ T, toFun T = 0 → T = 0
  smul : ∀ c : 𝕜, ∀ T, toFun (c • T) = ‖c‖ * toFun T
  triangle : ∀ S T, toFun (S + T) ≤ toFun S + toFun T
  compatible : ∀ (L : Y →L[𝕜] Y) (T : X →L[𝕜] Y)
    (R : X →L[𝕜] X), ‖L‖ ≤ 1 → ‖R‖ ≤ 1 →
      toFun (L ∘L T ∘L R) ≤ toFun T

/-- Evaluate the norm on a bounded operator. -/
instance : CoeFun (CompatibleCrossOperatorNorm (𝕜 := 𝕜) (X := X) (Y := Y))
    (fun _ => (X →L[𝕜] Y) → ℝ) :=
  ⟨CompatibleCrossOperatorNorm.toFun⟩

end TauCeti.DavisKahan1970
