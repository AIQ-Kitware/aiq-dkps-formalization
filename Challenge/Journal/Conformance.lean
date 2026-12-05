/-
# Journal presentation theorem challenges

Read these statements with the corresponding conventional mathematical
statements in the manuscript. The shared imports define the mathematical
objects; none imports the five challenged declarations. The holes are the
intentional Comparator obligations, never part of the production proof.
-/
module

public import DavisKahan.Sources.DavisKahan1970.SineTheta.PresentationVocabulary
public import DavisKahan.FiniteDimensional.DirectRotation.Proposition44Vocabulary
public import DavisKahan.FiniteDimensional.DirectRotation.CounterexampleVocabulary
public import Challenge.Journal.MatchingConformance

public section
set_option warn.sorry false

namespace TauCeti.DavisKahan1970

open TauCeti.DavisKahan.Sylvester
open TauCeti.DavisKahan.ExactSinTheta
open TauCeti.DavisKahan
open scoped InnerProductSpace

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E F G H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Formalization 1: the full source sine-theta estimate. -/
theorem sinTheta_unbounded_estimate
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜)
    (A : E →ₗ.[𝕜] E) (A₀ : F →ₗ.[𝕜] F) (Λ₁ : G →ₗ.[𝕜] G)
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E) (F₁ : G →L[𝕜] E) (R : F →L[𝕜] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidual A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : FormBoundedSylvesterGap A₀ Λ₁ δ) :
    let sinTheta₀ := sourceDirectedSinThetaOperator E₀ F₀
    N.Mem sinTheta₀ → N.Mem R →
      δ * N.gaugeReal sinTheta₀ ≤ N.gaugeReal R := by
  sorry

end TauCeti.DavisKahan1970

namespace TauCeti.DavisKahan.FiniteDimensional.SmallAngleCounterexample

open ShortRotationCounterexample (E4)
open scoped InnerProductSpace

/-- Formalization 2: the mathematical counterexample, not a named construction. -/
theorem directRotation_traceNorm_counterexample
    (theta : ℝ) (hpos : 0 < theta) (hangle : theta < Real.pi / 2) :
    ∃ (U V : Submodule ℝ E4) (hUV : Submodule.IsAcute U V) (W : Ortho4),
      Module.finrank ℝ U = 2 ∧ Module.finrank ℝ V = 2 ∧
      U.map W.toLinearMap = V ∧
      U.principalAngles V 0 = theta ∧ U.principalAngles V 1 = theta ∧
      traceDisplacement W = 4 * Real.sin theta ∧
      traceDisplacement (directRotation U V hUV) = 8 * Real.sin (theta / 2) ∧
      traceDisplacement W < traceDisplacement (directRotation U V hUV) ∧
      ∀ Z : Ortho4, U.map Z.toLinearMap = V →
        traceDisplacement W ≤ traceDisplacement Z := by
  sorry

/-- The counterexample hypothesis alone refutes the printed universal claim. -/
theorem directRotation_traceNorm_counterexample_implies_not_proposition4_4
    (hcounterexample : DirectRotationTraceNormCounterexample) :
    ¬ DavisKahanProposition4_4_Finite.{0} := by
  sorry

end TauCeti.DavisKahan.FiniteDimensional.SmallAngleCounterexample
