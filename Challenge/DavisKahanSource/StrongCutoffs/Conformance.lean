module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

/-! Independent statements for the Davis–Kahan 1970 source results. -/

public section

set_option warn.sorry false

section

open ContinuousLinearMap (toPointwiseConvergenceCLM)

namespace TauCeti

namespace DavisKahan1970

section Lemma51

open Filter Topology

universe v w

/-- DK-5.1-lem. -/
theorem lemma5_1_complex
    {E F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type w} {P : ι → E →L[ℂ] E} {l : Filter ι}
    (hPproj : ∀ i, (P i).toLinearMap.IsSymmetricProjection)
    (hP : Tendsto
      (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E ∘ P) l
      (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E (ContinuousLinearMap.id ℂ E))))
    (n : ℕ) (K : E →L[ℂ] F) :
    Tendsto (fun i => ((K ∘L P i).singularValue n : ℝ))
      l (𝓝 ((K.singularValue n : ℝ))) := by
  sorry

/-- DK-5.1-lem. -/
theorem lemma5_1_real
    {E F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {ι : Type w} {P : ι → E →L[ℝ] E} {l : Filter ι}
    (hPproj : ∀ i, (P i).toLinearMap.IsSymmetricProjection)
    (hP : Tendsto
      (toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) E E ∘ P) l
      (𝓝 (toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) E E (ContinuousLinearMap.id ℝ E))))
    (n : ℕ) (K : E →L[ℝ] F) :
    Tendsto (fun i => ((K ∘L P i).singularValue n : ℝ))
      l (𝓝 ((K.singularValue n : ℝ))) := by
  sorry

end Lemma51

end DavisKahan1970

end TauCeti

end
