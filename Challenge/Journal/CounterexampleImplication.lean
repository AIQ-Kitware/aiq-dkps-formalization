module

public import Challenge.DavisKahanSource.Refutation.Vocabulary

/-! # The counterexample implies the printed proposition is false -/

public section

namespace DavisKahanStandalone

open TauCeti

theorem directRotation_traceNorm_counterexample_implies_not_proposition4_4
    (hcounterexample : DirectRotationTraceNormCounterexample) :
    ¬ DavisKahanProposition4_4_Finite.{0} := by
  intro hprop
  obtain ⟨U, V, W, hacute, _, _, hmap, hangle, _, _, _, hstrict, _⟩ :=
    hcounterexample (Real.pi / 6) (by positivity) (by linarith [Real.pi_pos])
  have hshort : U.principalAngles V 0 ≤ Real.pi / 3 := by
    rw [hangle]
    linarith [Real.pi_pos]
  have hle := hprop E4 U V hacute hshort W hmap
    (UnitarilyInvariantSeminorm.kyFan (𝕜 := ℝ) (E := E4) (F := E4) 4)
  have hcost : traceDisplacement (directRotation U V) ≤ traceDisplacement W.toLinearMap := by
    simpa only [traceDisplacement, UnitarilyInvariantSeminorm.kyFan_apply] using hle
  exact (not_le.mpr hstrict) hcost

end DavisKahanStandalone
