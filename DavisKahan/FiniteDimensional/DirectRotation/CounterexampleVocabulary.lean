/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-6.2
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.Basic
public import TauCeti.Analysis.InnerProductSpace.KyFan

/-! # Statement vocabulary for the four-dimensional counterexample

Only the ambient space, orthogonal maps and trace displacement are named
here. No source plane, target plane or competitor is part of this vocabulary.
-/
public section
noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.ShortRotationCounterexample

/-- The ambient space `ℝ⁴`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

end TauCeti.DavisKahan.FiniteDimensional.ShortRotationCounterexample

namespace TauCeti.DavisKahan.FiniteDimensional.SmallAngleCounterexample

open ShortRotationCounterexample (E4)

/-- Orthogonal transformations of the real four-dimensional ambient space. -/
abbrev Ortho4 := E4 ≃ₗᵢ[ℝ] E4

/-- The trace norm of the full displacement from the identity on `E4`. -/
@[expose] def traceDisplacement (W : Ortho4) : ℝ :=
  (LinearMap.id - W.toLinearMap).kyFanSum 4

/-- Every acute positive angle admits an attained, strictly improving trace-norm counterexample. -/
@[expose] def DirectRotationTraceNormCounterexample : Prop :=
  ∀ (theta : ℝ), 0 < theta → theta < Real.pi / 2 →
    ∃ (U V : Submodule ℝ E4) (hUV : Submodule.IsAcute U V) (W : Ortho4),
      Module.finrank ℝ U = 2 ∧ Module.finrank ℝ V = 2 ∧
      U.map W.toLinearMap = V ∧
      U.principalAngles V 0 = theta ∧ U.principalAngles V 1 = theta ∧
      traceDisplacement W = 4 * Real.sin theta ∧
      traceDisplacement (directRotation U V hUV) = 8 * Real.sin (theta / 2) ∧
      traceDisplacement W < traceDisplacement (directRotation U V hUV) ∧
      ∀ Z : Ortho4, U.map Z.toLinearMap = V →
        traceDisplacement W ≤ traceDisplacement Z

end TauCeti.DavisKahan.FiniteDimensional.SmallAngleCounterexample
