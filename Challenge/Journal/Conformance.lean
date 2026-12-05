module

public import Challenge.DavisKahanSource.HeadlineSine.Conformance
public import Challenge.DavisKahanSource.Refutation.Vocabulary
public import Challenge.Journal.MatchingConformance

/-! # Journal presentation theorem challenges -/

set_option warn.sorry false

public section

namespace DavisKahanStandalone

/-- Formalization 2. The counterexample with both trace costs and global optimality. -/
theorem directRotation_traceNorm_counterexample : DirectRotationTraceNormCounterexample := by
  sorry

/-- The exhibited counterexample refutes the printed Proposition 4.4. -/
theorem directRotation_traceNorm_counterexample_implies_not_proposition4_4
    (hcounterexample : DirectRotationTraceNormCounterexample) :
    ¬ DavisKahanProposition4_4_Finite.{0} := by
  sorry

end DavisKahanStandalone
