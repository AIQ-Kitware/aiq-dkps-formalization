/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Challenge.DavisKahanSource.HeadlineSine.Vocabulary
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.InnerProductSpace.Projection.AngleOperator
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Equivalence
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

/-! # Trial residuals, projection blocks, and singular-value energy -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The trial residual on the trial operator's domain. -/
structure IsTrialResidualEquation
    (A : E →ₗ.[𝕜] E) (A₀ : F →ₗ.[𝕜] F) (E₀ R : F →L[𝕜] E) : Prop where
  mapsDomain : ∀ x : A₀.domain, E₀ (x : F) ∈ A.domain
  residualEquation : ∀ x : A₀.domain,
    A ⟨E₀ (x : F), mapsDomain x⟩ - E₀ (A₀ x) = R (x : F)

/-- The block of `K` from `V` to `U`, extended by zero on the other blocks. -/
abbrev projectionBlock (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (K : E →L[𝕜] E) : E →L[𝕜] E :=
  U.starProjection ∘L K ∘L V.starProjection

/-- The sum of the two diagonal projection blocks of `K`. -/
abbrev diagonalPair (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (K : E →L[𝕜] E) : E →L[𝕜] E :=
  projectionBlock U V K + projectionBlock Uᗮ Vᗮ K

/-- The ambient sine is the modulus of the difference of the two projections. -/
abbrev ambientSine [CompleteSpace E] (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] : E →L[𝕜] E :=
  Submodule.sinAngleOperator U V

/-- The sum of the squares of the first `n` singular values. -/
abbrev approximationEnergy (T : E →L[𝕜] F) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (T.singularValue i : ℝ) ^ 2

end DavisKahanStandalone
