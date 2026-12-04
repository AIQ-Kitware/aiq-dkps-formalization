module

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

section Prop31

variable {𝕜 : Type*} [RCLike 𝕜]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- DK-3.1-prop. -/
theorem proposition3_1_separable [TopologicalSpace.SeparableSpace H]
    (hacute : Submodule.IsAcute U V) :
    acute_directRotation U V ∈ unitary (H →L[𝕜] H) ∧
      acute_directRotation U V * U.starProjection =
        V.starProjection * acute_directRotation U V ∧
      (U.starProjection * acute_directRotation U V * U.starProjection).IsPositive ∧
      (Uᗮ.starProjection * acute_directRotation U V * Uᗮ.starProjection).IsPositive ∧
      Uᗮ.starProjection * acute_directRotation U V * U.starProjection =
        -star (U.starProjection * acute_directRotation U V * Uᗮ.starProjection) ∧
      ∀ W : H →L[𝕜] H,
        W ∈ unitary (H →L[𝕜] H) →
        W * U.starProjection = V.starProjection * W →
        (U.starProjection * W * U.starProjection).IsPositive →
        (Uᗮ.starProjection * W * Uᗮ.starProjection).IsPositive →
        W = acute_directRotation U V := by
  sorry

end Prop31

section Prop32

variable {𝕜 : Type*} [RCLike 𝕜]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

/-- DK-3.2-prop. -/
theorem proposition3_2_exists_iff_crossedDefectsEquivalent_separable
    [TopologicalSpace.SeparableSpace H] :
    (∃ T : H →L[𝕜] H, IsDirectRotation U V T) ↔ CrossedDefectsEquivalent U V := by
  sorry

/-- DK-3.2-prop. -/
theorem proposition3_2_not_unique_separable [TopologicalSpace.SeparableSpace H]
    (hdefect : CrossedDefectsEquivalent U V) (hnonacute : ¬ Submodule.IsAcute U V) :
    ∃ T₁ T₂ : H →L[𝕜] H,
      IsDirectRotation U V T₁ ∧ IsDirectRotation U V T₂ ∧ T₁ ≠ T₂ := by
  sorry

end Prop32

section Prop35

variable {𝕜 : Type*} [RCLike 𝕜]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

attribute [local instance 100] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower

/-- DK-3.5-prop. -/
theorem proposition3_5_commutations_separable [TopologicalSpace.SeparableSpace H]
    (J : halmosSourceDefect U V ≃ₗᵢ[𝕜] halmosTargetDefect U V) :
    Commute (proposition3_5_angleOperator U V) (U.starProjection) ∧
      Commute (proposition3_5_angleOperator U V) (V.starProjection) ∧
      Commute (proposition3_5_angleOperator U V) (corollary3_2_nonacuteQuarterTurn U V J) ∧
      Commute (proposition3_5_angleOperator U V) (nonacuteDirectRotation U V J) := by
  sorry

/-- DK-3.5-prop. -/
theorem proposition3_5_eigenvector_angle_separable [TopologicalSpace.SeparableSpace H]
    (J : halmosSourceDefect U V ≃ₗᵢ[𝕜] halmosTargetDefect U V)
    {x : H} (hx0 : x ≠ 0) {θ : ℝ}
    (hx : proposition3_5_angleOperator U V x = ((θ : ℝ) : 𝕜) • x) :
    TauCeti.vectorAngle 𝕜 x (nonacuteDirectRotation U V J x) = θ := by
  sorry

/-- DK-3.5-prop. -/
theorem proposition3_5_angleEigenspace_uniqueMaximal_separable [TopologicalSpace.SeparableSpace H]
    (hacute : Submodule.IsAcute U V) {θ : ℝ}
    (hθ : Module.End.HasEigenvalue (proposition3_5_angleOperator U V).toLinearMap
      ((θ : ℝ) : 𝕜)) :
    IsPrintedFixedCosineReducingSubspace U V
        (proposition3_5_angleEigenspace U V θ) (Real.cos θ) ∧
      ∀ M : Submodule 𝕜 H,
        IsPrintedFixedCosineReducingSubspace U V M (Real.cos θ) →
          M ≤ proposition3_5_angleEigenspace U V θ := by
  sorry

/-- DK-3.2-cor. -/
theorem corollary3_2_separable [TopologicalSpace.SeparableSpace H]
    (J : halmosSourceDefect U V ≃ₗᵢ[𝕜] halmosTargetDefect U V) :
    proposition3_5_angleOperator V U = proposition3_5_angleOperator U V ∧
      corollary3_2_nonacuteQuarterTurn V U (swapCrossedDefectEquiv U V J) =
        -corollary3_2_nonacuteQuarterTurn U V J ∧
      nonacuteDirectRotation V U (swapCrossedDefectEquiv U V J) =
        star (nonacuteDirectRotation U V J) := by
  sorry

end Prop35

section Prop33Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- DK-3.3-prop. -/
theorem proposition3_3_complex_forward_separable [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H)
    (hunitary : T ∈ unitary (H →L[ℂ] H))
    (hintertwines : T * U.starProjection = V.starProjection * T)
    (hsource_pos : (U.starProjection * T * U.starProjection).IsPositive)
    (hcomplement_pos : (Uᗮ.starProjection * T * Uᗮ.starProjection).IsPositive)
    (hcrossed : Uᗮ.starProjection * T * U.starProjection =
      -star (U.starProjection * T * Uᗮ.starProjection)) :
    IsPrincipalUnitarySquareRoot (spectraReflectionProduct U V) T := by
  sorry

/-- DK-3.3-prop. -/
theorem proposition3_3_complex_converse_separable [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H)
    (hroot : IsPrincipalUnitarySquareRoot (spectraReflectionProduct U V) T)
    (hcross : T '' (halmosSourceDefect U V : Set H) =
      (halmosTargetDefect U V : Set H)) :
    T ∈ unitary (H →L[ℂ] H) ∧
      T * U.starProjection = V.starProjection * T ∧
      (U.starProjection * T * U.starProjection).IsPositive ∧
      (Uᗮ.starProjection * T * Uᗮ.starProjection).IsPositive ∧
      Uᗮ.starProjection * T * U.starProjection =
        -star (U.starProjection * T * Uᗮ.starProjection) := by
  sorry

end Prop33Complex

section Prop33Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- DK-3.3-prop. -/
theorem proposition3_3_real_forward_separable [TopologicalSpace.SeparableSpace E]
    (T : E →L[ℝ] E)
    (hunitary : T ∈ unitary (E →L[ℝ] E))
    (hintertwines : T * U.starProjection = V.starProjection * T)
    (hsource_pos : (U.starProjection * T * U.starProjection).IsPositive)
    (hcomplement_pos : (Uᗮ.starProjection * T * Uᗮ.starProjection).IsPositive)
    (hcrossed : Uᗮ.starProjection * T * U.starProjection =
      -star (U.starProjection * T * Uᗮ.starProjection)) :
    IsRealPrincipalUnitarySquareRoot U V T := by
  sorry

/-- DK-3.3-prop. -/
theorem proposition3_3_real_converse_separable [TopologicalSpace.SeparableSpace E]
    (T : E →L[ℝ] E)
    (hroot : IsRealPrincipalUnitarySquareRoot U V T)
    (hcross : T '' (halmosSourceDefect U V : Set E) =
      (halmosTargetDefect U V : Set E)) :
    T ∈ unitary (E →L[ℝ] E) ∧
      T * U.starProjection = V.starProjection * T ∧
      (U.starProjection * T * U.starProjection).IsPositive ∧
      (Uᗮ.starProjection * T * Uᗮ.starProjection).IsPositive ∧
      Uᗮ.starProjection * T * U.starProjection =
        -star (U.starProjection * T * Uᗮ.starProjection) := by
  sorry

end Prop33Real

section Prop34Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- DK-3.4-prop. -/
theorem proposition3_4_full_complex_separable [TopologicalSpace.SeparableSpace H]
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (W : H →L[ℂ] H)
    (hunitary : W ∈ unitary (H →L[ℂ] H))
    (hintertwines : W * U.starProjection = V.starProjection * W)
    (hcrossed : Uᗮ.starProjection * W * U.starProjection =
      -star (U.starProjection * W * Uᗮ.starProjection))
    (hsource_pos : (U.starProjection * W * U.starProjection).IsPositive)
    (hcomplement_pos : (Uᗮ.starProjection * W * Uᗮ.starProjection).IsPositive)
    (hcos : ∀ x ∈ U, ‖x‖ ^ 2 / 2 ≤ ‖V.starProjection x‖ ^ 2) :
    (W * W) ∈ unitary (H →L[ℂ] H) ∧
      (W * W) * (reflectedSubspace U V).starProjection =
        V.starProjection * (W * W) ∧
      ((reflectedSubspace U V).starProjection * (W * W) *
        (reflectedSubspace U V).starProjection).IsPositive ∧
      ((reflectedSubspace U V)ᗮ.starProjection * (W * W) *
        (reflectedSubspace U V)ᗮ.starProjection).IsPositive ∧
      (reflectedSubspace U V)ᗮ.starProjection * (W * W) *
          (reflectedSubspace U V).starProjection =
        -star ((reflectedSubspace U V).starProjection * (W * W) *
          (reflectedSubspace U V)ᗮ.starProjection) := by
  sorry

end Prop34Complex

section Prop34Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- DK-3.4-prop. -/
theorem proposition3_4_full_real_separable [TopologicalSpace.SeparableSpace E]
    (W : E →L[ℝ] E)
    (hunitary : W ∈ unitary (E →L[ℝ] E))
    (hintertwines : W * U.starProjection = V.starProjection * W)
    (hcrossed : Uᗮ.starProjection * W * U.starProjection =
      -star (U.starProjection * W * Uᗮ.starProjection))
    (hsource_pos : (U.starProjection * W * U.starProjection).IsPositive)
    (hcomplement_pos : (Uᗮ.starProjection * W * Uᗮ.starProjection).IsPositive)
    (hcos : ∀ x ∈ U, ‖x‖ ^ 2 / 2 ≤ ‖V.starProjection x‖ ^ 2) :
    (W * W) ∈ unitary (E →L[ℝ] E) ∧
      (W * W) * (reflectedSubspace U V).starProjection =
        V.starProjection * (W * W) ∧
      ((reflectedSubspace U V).starProjection * (W * W) *
        (reflectedSubspace U V).starProjection).IsPositive ∧
      ((reflectedSubspace U V)ᗮ.starProjection * (W * W) *
        (reflectedSubspace U V)ᗮ.starProjection).IsPositive ∧
      (reflectedSubspace U V)ᗮ.starProjection * (W * W) *
          (reflectedSubspace U V).starProjection =
        -star ((reflectedSubspace U V).starProjection * (W * W) *
          (reflectedSubspace U V)ᗮ.starProjection) := by
  sorry

end Prop34Real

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

section Prop42

/-- DK-4.2-prop. -/
theorem proposition4_2_compact_nonacute_separable {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (TauCeti.principalSineOperator U V))
    (hcrossed : DavisKahan.CrossedDefectsEquivalent U V)
    {ι : Type v} (b : HilbertBasis ι ℂ U)
    (W : H →L[ℂ] H) (hWunitary : W ∈ unitary (H →L[ℂ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    (∑' n : ℕ, ENNReal.ofReal
        (Real.sin (TauCeti.principalAngleSequence U V n)) ^ 2) ≤
      ∑' i, ENNReal.ofReal
        (DavisKahan.Section4.displacementAngleSineSq W ((b i : U) : H)) := by
  sorry

/-- DK-4.2-prop. -/
theorem proposition4_2_compact_nonacute_real_separable {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (TauCeti.principalSineOperator U V))
    (hcrossed : DavisKahan.CrossedDefectsEquivalent U V)
    {ι : Type v} (b : HilbertBasis ι ℝ U) (W : E →L[ℝ] E)
    (hWunitary : W ∈ unitary (E →L[ℝ] E))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    (∑' n : ℕ, ENNReal.ofReal
        (Real.sin (TauCeti.principalAngleSequence U V n)) ^ 2) ≤
      ∑' i, ENNReal.ofReal
        (displacementAngleSineSqR W ((b i : U) : E)) := by
  sorry

end Prop42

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
