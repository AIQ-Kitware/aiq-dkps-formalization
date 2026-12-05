/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import Challenge.DavisKahanSource.Geometry.ClassificationVocabulary
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Realizing angle operators by pairs of orthogonal projections -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection
attribute [local instance 100] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

variable {𝕜 E F H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The orthogonal complement of the zero-angle space. -/
noncomputable abbrev nonzeroAnglePart (Θ : E →L[𝕜] E) : Submodule 𝕜 E :=
  (LinearMap.ker (cfc Real.sin Θ : E →L[𝕜] E).toLinearMap)ᗮ

/-- Compare the spectral models after discarding the zero-angle spaces. -/
@[expose] def SameMultiplicityAwayFromZero (Θ₀ : E →L[𝕜] E) (Θ₁ : F →L[𝕜] F) : Prop :=
  SameSpectralMultiplicity
    ((nonzeroAnglePart Θ₀).orthogonalProjectionOnto ∘L Θ₀ ∘L (nonzeroAnglePart Θ₀).subtypeL)
    ((nonzeroAnglePart Θ₁).orthogonalProjectionOnto ∘L Θ₁ ∘L (nonzeroAnglePart Θ₁).subtypeL)

/-- The first summand of the Hilbert direct sum. -/
@[expose] def leftSummand (𝕜 : Type*) [RCLike 𝕜]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] :
    Submodule 𝕜 (WithLp 2 (E × F)) :=
  LinearMap.ker (WithLp.sndL 2 𝕜 E F).toLinearMap

/-- The angle data are realized by a pair of subspaces in the ambient space.
In the coordinates of the Hilbert direct sum, the first subspace is the
left summand and the projection onto the second is the indicated block matrix. -/
@[expose] def RealizesAngleOperators
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (C₀ S₀ : E →L[𝕜] E) (C₁ S₁ : F →L[𝕜] F) : Prop :=
  ∃ (P Q : Submodule 𝕜 H) (e : WithLp 2 (E × F) ≃ₗᵢ[𝕜] H)
      (J : E →L[𝕜] F) (hQ : Q.HasOrthogonalProjection),
    P = (leftSummand 𝕜 E F).map e.toLinearMap ∧
      J ∘L C₀ = C₁ ∘L J ∧ J ∘L S₀ = S₁ ∘L J ∧
      J.adjoint ∘L J ∘L S₀ = S₀ ∧ J ∘L J.adjoint ∘L S₁ = S₁ ∧
      (letI := hQ; ∀ x y, Q.starProjection (e (WithLp.toLp 2 (x, y))) =
        e (WithLp.toLp 2 (C₀ (C₀ x) + C₀ (S₀ (J.adjoint y)), J (S₀ (C₀ x)) + S₁ (S₁ y))))

end DavisKahanStandalone
