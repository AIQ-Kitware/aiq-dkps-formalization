/- # Production endpoints for the journal Comparator challenges -/
module

public import Challenge.DavisKahanSource.HeadlineSine.Leaderboard
public import Challenge.Journal.CounterexampleImplication
public import DavisKahan.FiniteDimensional.DirectRotation.TraceOptimality
public import DavisKahan.FiniteDimensional.DirectRotation.RealNuclearMatching
public import Challenge.Journal.MatchingVocabulary

public section

namespace DavisKahanStandalone

open TauCeti.DavisKahan.FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The trace-norm matching value is attained among all orthogonal transporters. -/
theorem real_nuclear_transport_matching
    (K L : Submodule ℝ E) (hKL : Module.finrank ℝ K = Module.finrank ℝ L) :
    IsLeast (realTransportCosts 1 K L)
      (realNuclearMatchingMinimum (positivePrincipalAngles K L)) :=
  TauCeti.DavisKahan.FiniteDimensional.RealTransport.real_nuclear_transport_matching K L hKL

/-- The scalar variational pair weights give the attained Schatten-power minimum. -/
theorem real_schatten_transport_matching
    (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2)
    (K L : Submodule ℝ E) (hKL : Module.finrank ℝ K = Module.finrank ℝ L) :
    IsLeast (realTransportCosts p K L)
      (realPositiveSchattenMatchingMinimum p (positivePrincipalAngles K L)) := by
  change IsLeast (RealTransport.realTransportCosts p K L)
    (RealTransport.realVariationalMatchingMinimum p (positivePrincipalAngles K L))
  have hangles : ∀ i, positivePrincipalAngles K L i ∈ Set.Icc 0 (Real.pi / 2) :=
    fun i => ⟨K.principalAngles_nonneg L i.val, K.principalAngles_le_pi_div_two L i.val⟩
  rcases hp1.eq_or_lt with rfl | hp1
  · rw [RealTransport.realVariationalMatchingMinimum_one _ hangles]
    exact RealTransport.real_nuclear_transport_matching K L hKL
  · rw [RealTransport.realVariationalMatchingMinimum_eq_positive p hp1 hp2 _ hangles]
    exact RealTransport.real_schatten_transport_matching p hp1.le hp2 K L hKL

theorem directRotation_traceNorm_counterexample : DirectRotationTraceNormCounterexample := by
  intro theta hpos hangle
  obtain ⟨U, V, hUV, W, hU, hV, hmap, hangle₀, hangle₁, hW, hD, hstrict, hmin⟩ :=
    TauCeti.DavisKahan.FiniteDimensional.SmallAngleCounterexample.directRotation_traceNorm_counterexample
      theta hpos hangle
  have hrotation :
      (TauCeti.DavisKahan.FiniteDimensional.directRotation U V hUV).toLinearMap =
        directRotation U V :=
    TauCeti.DavisKahan.FiniteDimensional.directRotation_toLinearMap U V hUV
  refine ⟨U, V, W, hUV, hU, hV, hmap, hangle₀, hangle₁, hW, ?_, ?_, hmin⟩
  · rw [← hrotation]
    exact hD
  · rw [← hrotation]
    exact hstrict

/-- The actual exhibited counterexample refutes the printed proposition. -/
theorem journal_not_proposition4_4 : ¬ DavisKahanProposition4_4_Finite.{0} :=
  directRotation_traceNorm_counterexample_implies_not_proposition4_4
    directRotation_traceNorm_counterexample

end DavisKahanStandalone

#print axioms DavisKahanStandalone.real_nuclear_transport_matching
#print axioms DavisKahanStandalone.real_schatten_transport_matching
#print axioms DavisKahanStandalone.directRotation_traceNorm_counterexample
#print axioms DavisKahanStandalone.directRotation_traceNorm_counterexample_implies_not_proposition4_4
