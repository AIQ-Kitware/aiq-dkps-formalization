module

public import Challenge.Journal.MatchingVocabulary

/-! # Formalization 3 in Mathlib and Tau Ceti vocabulary -/

set_option warn.sorry false

public section

namespace DavisKahanStandalone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Formalization 3a. The attained trace-norm matching minimum. -/
theorem real_nuclear_transport_matching
    (K L : Submodule ℝ E) (hKL : Module.finrank ℝ K = Module.finrank ℝ L) :
    IsLeast (realTransportCosts 1 K L)
      (realNuclearMatchingMinimum (positivePrincipalAngles K L)) := by
  sorry

/-- Formalization 3b. The attained Schatten-power matching minimum. -/
theorem real_schatten_transport_matching
    (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2)
    (K L : Submodule ℝ E) (hKL : Module.finrank ℝ K = Module.finrank ℝ L) :
    IsLeast (realTransportCosts p K L)
      (realPositiveSchattenMatchingMinimum p (positivePrincipalAngles K L)) := by
  sorry

end DavisKahanStandalone
