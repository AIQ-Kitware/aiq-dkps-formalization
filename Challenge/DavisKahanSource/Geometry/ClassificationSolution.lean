module

public import Challenge.DavisKahanSource.Geometry.ClassificationVocabulary
public import Challenge.DavisKahanSource.Geometry.MultiplicityBridge
public import DavisKahan.Sources.DavisKahan1970.SeparableSourceScope

/-! # Classification by the four intersections and the generic angle -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

universe u v

section Bridges

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable (U V : Submodule 𝕜 E) (U' V' : Submodule 𝕜 F)

/-- The two invariants name the same four intersections. -/
theorem sameElementaryDimensions_iff_source :
    SameElementaryDimensions U V U' V' ↔ TauCeti.DavisKahan.SameHalmosTrivialDimensions U V U' V' := by
  constructor
  · rintro ⟨hc, hs, ht, he⟩
    exact ⟨hc, hs, ht, he⟩
  · rintro ⟨hc, hs, ht, he⟩
    exact ⟨hc, hs, ht, he⟩

end Bridges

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
  rw [sameElementaryDimensions_iff_source]
  exact TauCeti.DavisKahan1970.corollary3_1_compact_defectBlock_sourceAngleList_classification_separable
    W₁ X₁ W₂ X₂ hcompact₁ hcompact₂

end Cor31

section SourceAngleInvariant

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]

variable {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

variable (U₁ V₁ : Submodule ℂ H₁) [U₁.HasOrthogonalProjection] [V₁.HasOrthogonalProjection]

variable (U₂ V₂ : Submodule ℂ H₂) [U₂.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]

open scoped Pointwise

set_option maxSynthPendingDepth 3

private theorem genericAngle_eq_source_complex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U V : Submodule ℂ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    genericAngle U V = TauCeti.DavisKahan1970.genericAngleBlock U V := by
  unfold genericAngle TauCeti.DavisKahan1970.genericAngleBlock
  have halg : ContinuousLinearMap.realAlgebra (𝕜 := ℂ) (E := genericSource U V) =
      (ContinuousLinearMap.algebra : Algebra ℝ (genericSource U V →L[ℂ] genericSource U V)) :=
    ContinuousLinearMap.realAlgebra_eq_of_isScalarTower _ inferInstance
  congr 1
  exact proof_irrel_heq _ _

/-- DK-3.1-thm. -/
theorem theorem3_1_spectralMultiplicity_classification_sourceAngle_complex
    [TopologicalSpace.SeparableSpace H₁] [TopologicalSpace.SeparableSpace H₂] :
    PairOfSubspacesUnitaryEquivalent U₁ V₁ U₂ V₂ ↔
      SameElementaryDimensions U₁ V₁ U₂ V₂ ∧
      SameSpectralMultiplicity
        (genericAngle U₁ V₁)
        (genericAngle U₂ V₂) := by
  rw [sameElementaryDimensions_iff_source, sameSpectralMultiplicity_iff_source,
    genericAngle_eq_source_complex, genericAngle_eq_source_complex]
  exact TauCeti.DavisKahan1970.theorem3_1_spectralMultiplicity_classification_sourceAngle_complex
    U₁ V₁ U₂ V₂

end SourceAngleInvariant

section SourceAngleInvariantReal

open scoped Pointwise

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

variable {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

variable (U₁ V₁ : Submodule ℝ H₁) [U₁.HasOrthogonalProjection] [V₁.HasOrthogonalProjection]

variable (U₂ V₂ : Submodule ℝ H₂) [U₂.HasOrthogonalProjection] [V₂.HasOrthogonalProjection]

set_option maxSynthPendingDepth 3

private theorem genericAngle_eq_source_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] :
    genericAngle U V = TauCeti.DavisKahan1970.genericAngleBlockReal U V := by
  unfold genericAngle TauCeti.DavisKahan1970.genericAngleBlockReal
  have halg : ContinuousLinearMap.realAlgebra (𝕜 := ℝ) (E := genericSource U V) =
      (ContinuousLinearMap.algebra : Algebra ℝ (genericSource U V →L[ℝ] genericSource U V)) :=
    ContinuousLinearMap.realAlgebra_eq_of_isScalarTower _ inferInstance
  congr 1
  exact proof_irrel_heq _ _

/-- DK-3.1-thm. -/
theorem theorem3_1_spectralMultiplicity_classification_sourceAngle_real
    [TopologicalSpace.SeparableSpace H₁] [TopologicalSpace.SeparableSpace H₂] :
    PairOfSubspacesUnitaryEquivalent U₁ V₁ U₂ V₂ ↔
      SameElementaryDimensions U₁ V₁ U₂ V₂ ∧
      SameSpectralMultiplicity
        (genericAngle U₁ V₁)
        (genericAngle U₂ V₂) := by
  rw [sameElementaryDimensions_iff_source, sameSpectralMultiplicity_iff_source,
    genericAngle_eq_source_real, genericAngle_eq_source_real]
  exact TauCeti.DavisKahan1970.theorem3_1_spectralMultiplicity_classification_sourceAngle_real
    U₁ V₁ U₂ V₂

end SourceAngleInvariantReal

end DavisKahanStandalone
