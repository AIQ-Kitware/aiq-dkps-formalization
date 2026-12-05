/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Challenge.DavisKahanSource.Geometry.MultiplicityVocabulary
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-! # The elementary intersections and the generic angle of a pair of subspaces -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection
attribute [local instance 100] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A unitary carries each of the two subspaces onto its counterpart. -/
@[expose] def PairOfSubspacesUnitaryEquivalent
    (U V : Submodule 𝕜 E) (U' V' : Submodule 𝕜 F) : Prop :=
  ∃ e : E ≃ₗᵢ[𝕜] F, U.map e.toLinearMap = U' ∧ V.map e.toLinearMap = V'

/-- Equality of the Hilbert dimensions of the four elementary intersections. -/
structure SameElementaryDimensions
    (U V : Submodule 𝕜 E) (U' V' : Submodule 𝕜 F) : Prop where
  common : Nonempty ((U ⊓ V : Submodule 𝕜 E) ≃ₗᵢ[𝕜] (U' ⊓ V' : Submodule 𝕜 F))
  sourceDefect : Nonempty ((U ⊓ Vᗮ : Submodule 𝕜 E) ≃ₗᵢ[𝕜] (U' ⊓ V'ᗮ : Submodule 𝕜 F))
  targetDefect : Nonempty ((Uᗮ ⊓ V : Submodule 𝕜 E) ≃ₗᵢ[𝕜] (U'ᗮ ⊓ V' : Submodule 𝕜 F))
  exterior : Nonempty ((Uᗮ ⊓ Vᗮ : Submodule 𝕜 E) ≃ₗᵢ[𝕜] (U'ᗮ ⊓ V'ᗮ : Submodule 𝕜 F))

/-- The source-subspace half of the orthogonal complement of the elementary intersections. -/
noncomputable abbrev genericSource (U V : Submodule 𝕜 E) : Submodule 𝕜 E :=
  U ⊓ (((U ⊓ V) ⊔ (U ⊓ Vᗮ)) ⊔ ((Uᗮ ⊓ V) ⊔ (Uᗮ ⊓ Vᗮ)))ᗮ

variable [CompleteSpace E]

/-- The compressed target projection on the generic source space is `cos² Θ`. -/
@[expose] def genericCosineSquare (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    genericSource U V →L[𝕜] genericSource U V :=
  (genericSource U V).orthogonalProjectionOnto ∘L V.starProjection ∘L (genericSource U V).subtypeL

/-- The angle on the generic source space, obtained by applying `arccos ∘ sqrt`. -/
@[expose] def genericAngle (U V : Submodule 𝕜 E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    genericSource U V →L[𝕜] genericSource U V :=
  cfc (fun t : ℝ => Real.arccos (Real.sqrt t)) (genericCosineSquare U V)

/-- The angle list of a compact positive sine-square block. -/
@[expose] def compactAngleList (A : E →L[𝕜] E) (n : ℕ) : ℝ :=
  Real.arcsin (Real.sqrt (A.singularValue n : ℝ))

end DavisKahanStandalone
