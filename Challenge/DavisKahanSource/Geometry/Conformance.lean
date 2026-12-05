module

public import Challenge.DavisKahanSource.Geometry.AngleConformance
public import Challenge.DavisKahanSource.Geometry.RotationConformance
public import DavisKahan.Geometry.Halmos.AngleSequenceRealization
public import DavisKahan.Sources.DavisKahan1970.Section3AcuteDirectRotation
public import DavisKahan.Sources.DavisKahan1970.Section3AngleVocabulary
public import DavisKahan.Sources.DavisKahan1970.Section3CompactAngleVocabulary
public import DavisKahan.Sources.DavisKahan1970.Section3PrincipalSquareRoot
public import DavisKahan.Sources.DavisKahan1970.Section3Proposition34Real
public import DavisKahan.Sources.DavisKahan1970.Section3Proposition35
public import DavisKahan.Sources.DavisKahan1970.Section3RealizationVocabulary
public import DavisKahan.Sources.DavisKahan1970.Section4Real
public import DavisKahan.SpectralTheory.Real.SpectralMultiplicityClassification

/-! Independent statements for the Davis–Kahan 1970 source results. -/

public section

set_option warn.sorry false

section

open TauCeti.DavisKahan.Sylvester

open TauCeti.DavisKahan.Angle

namespace TauCeti

namespace DavisKahan1970

open scoped InnerProductSpace ComplexOrder

open DavisKahan

open TauCeti.DavisKahan

open TauCeti.DavisKahanExt

noncomputable section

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
      SameHalmosTrivialDimensions W₁ X₁ W₂ X₂ ∧
      compactAngleList (genericCosineBlock W₁ X₁ᗮ) =
        compactAngleList (genericCosineBlock W₂ X₂ᗮ) := by
  sorry

end Cor31

end

end DavisKahan1970

end TauCeti

end

section

open TauCeti.DavisKahan.Sylvester

open scoped InnerProductSpace

namespace TauCeti

namespace DavisKahan1970

open TauCeti.DavisKahan

universe u v

section Realization

/-- DK-3.1-cor. -/
theorem corollary3_1_realization_zeroMultiplicity_sourceScope (𝕜 : Type*) [RCLike 𝕜]
    (θ : ℕ → ℝ)
    (Z₀ : Type*) [NormedAddCommGroup Z₀] [InnerProductSpace 𝕜 Z₀] [CompleteSpace Z₀]
    [TopologicalSpace.SeparableSpace Z₀]
    (Z₁ : Type*) [NormedAddCommGroup Z₁] [InnerProductSpace 𝕜 Z₁] [CompleteSpace Z₁]
    [TopologicalSpace.SeparableSpace Z₁]
    (hθ0 : ∀ n, 0 ≤ θ n) (hθ2 : ∀ n, θ n ≤ Real.pi / 2) (hanti : Antitone θ)
    (hlim : Filter.Tendsto θ Filter.atTop (nhds 0)) (hne : ∀ n, θ n ≠ 0) :
    IsCompactOperator
        ((sourceSubspace 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
              (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁))).starProjection ∘L
          (ContinuousLinearMap.id 𝕜
              (WithLp 2 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀) ×
                WithLp 2 (AngleSequenceSpace 𝕜 × Z₁))) -
            (angleSequenceZeroDatum 𝕜 θ Z₀ Z₁).targetSubspace.starProjection) ∘L
          (sourceSubspace 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
              (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁))).starProjection) ∧
      compactAngleEigenvalueList
          ((sourceSubspace 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
                (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁))).starProjection ∘L
            (ContinuousLinearMap.id 𝕜
                (WithLp 2 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀) ×
                  WithLp 2 (AngleSequenceSpace 𝕜 × Z₁))) -
              (angleSequenceZeroDatum 𝕜 θ Z₀ Z₁).targetSubspace.starProjection) ∘L
            (sourceSubspace 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
                (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁))).starProjection) =
        (fun n => Real.sin (θ n) ^ 2) ∧
      halmosCommonPart
          (sourceSubspace 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
            (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁)))
          (angleSequenceZeroDatum 𝕜 θ Z₀ Z₁).targetSubspace =
        Submodule.map
          (modelInl 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
              (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁)) :
            WithLp 2 (AngleSequenceSpace 𝕜 × Z₀) →ₗ[𝕜] _)
          (Submodule.map
            (modelInr 𝕜 (AngleSequenceSpace 𝕜) Z₀ :
              Z₀ →ₗ[𝕜] WithLp 2 (AngleSequenceSpace 𝕜 × Z₀)) ⊤) ∧
      halmosExteriorPart
          (sourceSubspace 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
            (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁)))
          (angleSequenceZeroDatum 𝕜 θ Z₀ Z₁).targetSubspace =
        Submodule.map
          (modelInr 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
              (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁)) :
            WithLp 2 (AngleSequenceSpace 𝕜 × Z₁) →ₗ[𝕜] _)
          (Submodule.map
            (modelInr 𝕜 (AngleSequenceSpace 𝕜) Z₁ :
              Z₁ →ₗ[𝕜] WithLp 2 (AngleSequenceSpace 𝕜 × Z₁)) ⊤) := by
  sorry

end Realization

end DavisKahan1970

end TauCeti

end

section

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

attribute [local instance] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower
  ContinuousLinearMap.instStarOrderedRingRCLike

open scoped InnerProductSpace

namespace TauCeti

namespace DavisKahan1970

open TauCeti.DavisKahan

universe u v w

section OfMultiplicity

variable {E₂ : Type u} [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]

variable {F₂ : Type v} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]

attribute [local instance] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

section AwayFromZero

variable {𝕜' : Type*} [RCLike 𝕜']

variable {G₀ : Type u} [NormedAddCommGroup G₀] [InnerProductSpace 𝕜' G₀] [CompleteSpace G₀]

variable {G₁ : Type v} [NormedAddCommGroup G₁] [InnerProductSpace 𝕜' G₁] [CompleteSpace G₁]

variable {Θ₀ : G₀ →L[𝕜'] G₀} {Θ₁ : G₁ →L[𝕜'] G₁}

section Fields

section AmbientDimension

section SourceScope

variable {A₀ : Type u} [NormedAddCommGroup A₀] [CompleteSpace A₀]

variable {A₁ : Type v} [NormedAddCommGroup A₁] [CompleteSpace A₁]

variable {H : Type w} [NormedAddCommGroup H] [CompleteSpace H]

/-- DK-3.1-thm. -/
theorem theorem3_1_realization_sourceExact_complex
    [InnerProductSpace ℂ A₀] [InnerProductSpace ℂ A₁] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H]
    {Θ₀ : A₀ →L[ℂ] A₀} {Θ₁ : A₁ →L[ℂ] A₁}
    (hΘ₀ : IsSelfAdjoint Θ₀) (hΘ₁ : IsSelfAdjoint Θ₁)
    (hspec₀ : spectrum ℝ Θ₀ ⊆ Set.Icc 0 (Real.pi / 2))
    (hspec₁ : spectrum ℝ Θ₁ ⊆ Set.Icc 0 (Real.pi / 2))
    (hmult : SameSpectralMultiplicityAwayFromZero hΘ₀ hΘ₁)
    (hdim : SameHilbertDimensionSum ℂ A₀ A₁ H) :
    ∃ (P Q : Submodule ℂ H) (d : TauCeti.DavisKahan.HalmosAngleDatum ℂ A₀ A₁),
      d.cos₀ = cfc Real.cos Θ₀ ∧ d.sin₀ = cfc Real.sin Θ₀ ∧
        d.cos₁ = cfc Real.cos Θ₁ ∧ d.sin₁ = cfc Real.sin Θ₁ ∧
        TauCeti.DavisKahan.PairOfSubspacesUnitaryEquivalent
          (sourceSubspace ℂ A₀ A₁) d.targetSubspace P Q := by
  sorry

/-- DK-3.1-thm. -/
theorem theorem3_1_realization_sourceExact_real
    [InnerProductSpace ℝ A₀] [InnerProductSpace ℝ A₁] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H]
    {Θ₀ : A₀ →L[ℝ] A₀} {Θ₁ : A₁ →L[ℝ] A₁}
    (hΘ₀ : IsSelfAdjoint Θ₀) (hΘ₁ : IsSelfAdjoint Θ₁)
    (hspec₀ : spectrum ℝ Θ₀ ⊆ Set.Icc 0 (Real.pi / 2))
    (hspec₁ : spectrum ℝ Θ₁ ⊆ Set.Icc 0 (Real.pi / 2))
    (hmult : SameSpectralMultiplicityAwayFromZero hΘ₀ hΘ₁)
    (hdim : SameHilbertDimensionSum ℝ A₀ A₁ H) :
    ∃ (P Q : Submodule ℝ H) (d : TauCeti.DavisKahan.HalmosAngleDatum ℝ A₀ A₁),
      d.cos₀ = cfc Real.cos Θ₀ ∧ d.sin₀ = cfc Real.sin Θ₀ ∧
        d.cos₁ = cfc Real.cos Θ₁ ∧ d.sin₁ = cfc Real.sin Θ₁ ∧
        TauCeti.DavisKahan.PairOfSubspacesUnitaryEquivalent
          (sourceSubspace ℝ A₀ A₁) d.targetSubspace P Q := by
  sorry

end SourceScope

end AmbientDimension

end Fields

end AwayFromZero

end OfMultiplicity

end DavisKahan1970

end TauCeti

end

section

attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower
  ContinuousLinearMap.instStarOrderedRingRCLike

open TauCeti.DavisKahan.Sylvester

open scoped InnerProductSpace

namespace TauCeti

namespace DavisKahan1970

open DavisKahan

open DavisKahan.RealSpectralRestriction

universe u v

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
      SameHalmosTrivialDimensions U₁ V₁ U₂ V₂ ∧
      SameSpectralMultiplicity
        (genericAngleBlock U₁ V₁)
        (genericAngleBlock U₂ V₂) := by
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
      SameHalmosTrivialDimensions U₁ V₁ U₂ V₂ ∧
      SameSpectralMultiplicity
        (genericAngleBlockReal U₁ V₁)
        (genericAngleBlockReal U₂ V₂) := by
  sorry

end SourceAngleInvariantReal

end DavisKahan1970

end TauCeti

end
