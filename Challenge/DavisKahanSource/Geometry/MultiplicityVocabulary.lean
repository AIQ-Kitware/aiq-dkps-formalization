/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! # Spectral multiplicity from level sets of a multiplication model -/

public section
noncomputable section

namespace DavisKahanStandalone

open MeasureTheory

/-- The countable superlevel sets of the spectral multiplicity. The base measure
is finite, has bounded support, and is carried by the zeroth level set. -/
structure SpectralMultiplicityData where
  base : Measure ℂ
  bound : ℝ
  level : ℕ → Set ℂ
  base_finite : IsFiniteMeasure base
  bound_nonneg : 0 ≤ bound
  base_supported : base {z | bound < ‖z‖} = 0
  base_supported_level_zero : base (level 0)ᶜ = 0
  measurableSet_level : ∀ k, MeasurableSet (level k)
  antitone_level : Antitone level

/-- The restriction of the base measure to each level, placed on its own slice. -/
@[expose] def SpectralMultiplicityData.measure (D : SpectralMultiplicityData) : Measure (ℂ × ℕ) :=
  Measure.sum fun k => (D.base.restrict (D.level k)).map (fun z => (z, k))

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- In the spectral model, the operator acts as multiplication by the first coordinate. -/
@[expose] def HasMultiplicityModel (A : E →L[𝕜] E) (D : SpectralMultiplicityData) : Prop :=
  ∃ e : E ≃ₗᵢ[𝕜] Lp 𝕜 2 D.measure,
    ∀ x : E, (e (A x) : ℂ × ℕ → 𝕜) =ᵐ[D.measure]
      fun p => RCLike.map ℂ 𝕜 p.1 * e x p

/-- The model measures have the same measure class and the multiplicity level
sets agree up to null sets. -/
@[expose] def SameSpectralMultiplicity (A : E →L[𝕜] E) (B : F →L[𝕜] F) : Prop :=
  ∃ D D' : SpectralMultiplicityData,
    HasMultiplicityModel A D ∧ HasMultiplicityModel B D' ∧
      D.base ≪ D'.base ∧ D'.base ≪ D.base ∧
        ∀ k, D.base (symmDiff (D.level k) (D'.level k)) = 0

end DavisKahanStandalone
