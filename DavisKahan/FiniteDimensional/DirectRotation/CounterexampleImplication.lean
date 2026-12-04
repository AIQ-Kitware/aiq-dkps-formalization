/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.1-sol
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.CounterexampleVocabulary
public import DavisKahan.FiniteDimensional.DirectRotation.Proposition44Vocabulary

/-! The logical source correction uses only the statement of the counterexample.
Neither its coordinate construction nor the fixed-angle refutation is imported. -/
public section
namespace TauCeti.DavisKahan.FiniteDimensional.SmallAngleCounterexample

open ShortRotationCounterexample (E4)

/-- The exhibited strict improvement contradicts the printed universal norm claim. -/
theorem directRotation_traceNorm_counterexample_implies_not_proposition4_4
    (hcounterexample : DirectRotationTraceNormCounterexample) :
    ¬ DavisKahanProposition4_4_Finite.{0} := by
  intro hprop
  obtain ⟨U, V, hUV, W, _, _, hmap, hangle, _, _, _, hstrict, _⟩ :=
    hcounterexample (Real.pi / 6) (by positivity) (by linarith [Real.pi_pos])
  have hshort : U.principalAngles V 0 ≤ Real.pi / 3 := by
    rw [hangle]
    linarith [Real.pi_pos]
  have hle := hprop E4 U V hUV hshort W hmap
    (UnitarilyInvariantSeminorm.kyFan (𝕜 := ℝ) (E := E4) (F := E4) 4)
  have hle' : traceDisplacement (directRotation U V hUV) ≤ traceDisplacement W := by
    simpa only [traceDisplacement, UnitarilyInvariantSeminorm.kyFan_apply] using hle
  exact (not_le.mpr hstrict) hle'

end TauCeti.DavisKahan.FiniteDimensional.SmallAngleCounterexample
