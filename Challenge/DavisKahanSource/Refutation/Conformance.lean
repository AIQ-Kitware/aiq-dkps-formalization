module

public import Challenge.DavisKahanSource.Refutation.Vocabulary

/-! Independent statements for the Davis–Kahan 1970 source results. -/

public section

set_option warn.sorry false

namespace DavisKahanStandalone

/-- DK-4.4-prop. A counterexample refutes the universal norm comparison. -/
theorem proposition4_4_refuted :
    ¬ DavisKahanProposition4_4_Finite.{0} := by
  sorry

end DavisKahanStandalone
