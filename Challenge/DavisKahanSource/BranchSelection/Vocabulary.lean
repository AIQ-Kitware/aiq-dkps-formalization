/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Challenge.DavisKahanSource.AngleVocabulary
public import Challenge.DavisKahanSource.Geometry.RotationVocabulary
public import Challenge.DavisKahanSource.HeadlineSine.Vocabulary
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap

/-! # Reduced blocks, spectral placement and the maximal subspace angle -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The restriction to a reducing subspace, with its inherited domain. -/
abbrev reducingRestriction (A : H →ₗ.[𝕜] H) (U : Submodule 𝕜 H)
    [U.HasOrthogonalProjection] (hU : A.IsReducing U) : U →ₗ.[𝕜] U :=
  A.restrict (LinearPMap.isInvariant_iff.mp hU.isInvariant)

/-- An upper quadratic-form bound on the operator's domain. -/
@[expose] def FormUpperBound (A : H →ₗ.[𝕜] H) (c : ℝ) : Prop :=
  ∀ x : A.domain, RCLike.re ⟪A x, (x : H)⟫_𝕜 ≤ c * ‖(x : H)‖ ^ 2

/-- A lower quadratic-form bound on the operator's domain. -/
@[expose] def FormLowerBound (A : H →ₗ.[𝕜] H) (c : ℝ) : Prop :=
  ∀ x : A.domain, c * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜

/-- The maximal angle is the arcsine of the gap between the two projections. -/
noncomputable abbrev maximalAngle (P Q : Submodule 𝕜 H)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] : ℝ :=
  Real.arcsin (P.projectionGap Q)

end DavisKahanStandalone
