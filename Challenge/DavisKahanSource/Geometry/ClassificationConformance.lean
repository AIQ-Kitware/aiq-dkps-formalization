module

public import Challenge.DavisKahanSource.Geometry.ClassificationVocabulary
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

/-! # Classification by the four intersections and the generic angle -/

set_option warn.sorry false

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

universe u v

section Cor31

variable {𝕜 : Type*} [RCLike 𝕜]

/-- DK-3.1-cor. -/
theorem corollary3_1_compact_defectBlock_sourceAngleList_classification_separable
    {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [TopologicalSpace.SeparableSpace H₁]
    {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    [TopologicalSpace.SeparableSpace H₂]
    (W₁ X₁ : Submodule 𝕜 H₁) [W₁.HasOrthogonalProjection] [X₁.HasOrthogonalProjection]
    (W₂ X₂ : Submodule 𝕜 H₂) [W₂.HasOrthogonalProjection] [X₂.HasOrthogonalProjection]
    (hcompact₁ : IsCompactOperator
      (W₁.starProjection ∘L
        (ContinuousLinearMap.id 𝕜 H₁ - X₁.starProjection) ∘L
          W₁.starProjection))
    (hcompact₂ : IsCompactOperator
      (W₂.starProjection ∘L
        (ContinuousLinearMap.id 𝕜 H₂ - X₂.starProjection) ∘L
          W₂.starProjection)) :
    PairOfSubspacesUnitaryEquivalent W₁ X₁ W₂ X₂ ↔
      SameElementaryDimensions W₁ X₁ W₂ X₂ ∧
      compactAngleList (genericCosineSquare W₁ X₁ᗮ) =
        compactAngleList (genericCosineSquare W₂ X₂ᗮ) := by
  sorry

end Cor31

section SourceAngleInvariant

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]

variable {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

variable (U₁ V₁ : Submodule ℂ H₁) [U₁.HasOrthogonalProjection] [V₁.HasOrthogonalProjection]

variable (U₂ V₂ : Submodule ℂ H₂) [U₂.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]

open scoped Pointwise

set_option maxSynthPendingDepth 3

/-- DK-3.1-thm. -/
theorem theorem3_1_spectralMultiplicity_classification_sourceAngle_complex
    [TopologicalSpace.SeparableSpace H₁] [TopologicalSpace.SeparableSpace H₂] :
    PairOfSubspacesUnitaryEquivalent U₁ V₁ U₂ V₂ ↔
      SameElementaryDimensions U₁ V₁ U₂ V₂ ∧
      SameSpectralMultiplicity
        (genericAngle U₁ V₁)
        (genericAngle U₂ V₂) := by
  sorry

end SourceAngleInvariant

section SourceAngleInvariantReal

open scoped Pointwise

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

variable {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

variable (U₁ V₁ : Submodule ℝ H₁) [U₁.HasOrthogonalProjection] [V₁.HasOrthogonalProjection]

variable (U₂ V₂ : Submodule ℝ H₂) [U₂.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]

set_option maxSynthPendingDepth 3

/-- DK-3.1-thm. -/
theorem theorem3_1_spectralMultiplicity_classification_sourceAngle_real
    [TopologicalSpace.SeparableSpace H₁] [TopologicalSpace.SeparableSpace H₂] :
    PairOfSubspacesUnitaryEquivalent U₁ V₁ U₂ V₂ ↔
      SameElementaryDimensions U₁ V₁ U₂ V₂ ∧
      SameSpectralMultiplicity
        (genericAngle U₁ V₁)
        (genericAngle U₂ V₂) := by
  sorry

end SourceAngleInvariantReal

end DavisKahanStandalone
