module

public import Challenge.DavisKahanSource.Geometry.RotationVocabulary
public import DavisKahan.Sources.DavisKahan1970.SeparableSourceScope

/-! # Solutions for the standalone direct rotation statements -/

public section

namespace DavisKahanStandalone

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

private theorem isDirectRotation_iff_source (T : H →L[𝕜] H) :
    IsDirectRotation U V T ↔ TauCeti.DavisKahan.IsDirectRotation U V T := by
  constructor
  · rintro ⟨hu, hi, h₀, h₁, hc⟩
    exact ⟨hu, hi, h₀, h₁, hc⟩
  · rintro ⟨hu, hi, h₀, h₁, hc⟩
    exact ⟨hu, hi, h₀, h₁, hc⟩

/-- DK-3.1-prop. An acute pair has a unique unitary intertwiner with positive
diagonal blocks, and its off-diagonal blocks are negative adjoints. -/
theorem proposition3_1_separable [TopologicalSpace.SeparableSpace H] (hacute : U.IsAcute V) :
    ∃ T : H →L[𝕜] H,
      T ∈ unitary (H →L[𝕜] H) ∧ T * U.starProjection = V.starProjection * T ∧
      (U.starProjection * T * U.starProjection).IsPositive ∧
      (Uᗮ.starProjection * T * Uᗮ.starProjection).IsPositive ∧
      Uᗮ.starProjection * T * U.starProjection =
        -star (U.starProjection * T * Uᗮ.starProjection) ∧
      ∀ W : H →L[𝕜] H,
        W ∈ unitary (H →L[𝕜] H) → W * U.starProjection = V.starProjection * W →
        (U.starProjection * W * U.starProjection).IsPositive →
        (Uᗮ.starProjection * W * Uᗮ.starProjection).IsPositive → W = T := by
  exact ⟨_, TauCeti.DavisKahan1970.proposition3_1_separable U V hacute⟩

/-- DK-3.2-prop. Equality of the crossed defect dimensions characterizes existence. -/
theorem proposition3_2_exists_iff_crossedDefectsEquivalent_separable
    [TopologicalSpace.SeparableSpace H] :
    (∃ T : H →L[𝕜] H, IsDirectRotation U V T) ↔ CrossedDefectsEquivalent U V := by
  simp only [isDirectRotation_iff_source U V]
  exact TauCeti.DavisKahan1970.proposition3_2_exists_iff_crossedDefectsEquivalent_separable U V

/-- DK-3.2-prop. A nonacute pair with equal crossed defect dimensions has
distinct direct rotations. -/
theorem proposition3_2_not_unique_separable [TopologicalSpace.SeparableSpace H]
    (hdefect : CrossedDefectsEquivalent U V) (hnonacute : ¬ U.IsAcute V) :
    ∃ T₁ T₂ : H →L[𝕜] H,
      IsDirectRotation U V T₁ ∧ IsDirectRotation U V T₂ ∧ T₁ ≠ T₂ := by
  simp only [isDirectRotation_iff_source U V]
  exact TauCeti.DavisKahan1970.proposition3_2_not_unique_separable U V hdefect hnonacute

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
    IsPrincipalUnitarySquareRoot (reflectionProduct U V) T := by
  obtain ⟨hu, hs, hspec⟩ :=
    TauCeti.DavisKahan1970.proposition3_3_complex_forward_separable
      U V T hunitary hintertwines hsource_pos hcomplement_pos hcrossed
  exact ⟨hu, hs, hspec⟩

/-- DK-3.3-prop. -/
theorem proposition3_3_complex_converse_separable [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H)
    (hroot : IsPrincipalUnitarySquareRoot (reflectionProduct U V) T)
    (hcross : T '' ((U ⊓ Vᗮ : Submodule ℂ H) : Set H) =
      ((Uᗮ ⊓ V : Submodule ℂ H) : Set H)) :
    T ∈ unitary (H →L[ℂ] H) ∧
      T * U.starProjection = V.starProjection * T ∧
      (U.starProjection * T * U.starProjection).IsPositive ∧
      (Uᗮ.starProjection * T * Uᗮ.starProjection).IsPositive ∧
      Uᗮ.starProjection * T * U.starProjection =
        -star (U.starProjection * T * Uᗮ.starProjection) := by
  exact TauCeti.DavisKahan1970.proposition3_3_complex_converse_separable
    U V T ⟨hroot.unitary_mem, hroot.square_eq, hroot.spectrum_right_half_plane⟩ hcross

end Prop33Complex

section Prop33Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

open TauCeti.RealComplexification
open TauCeti.DavisKahan (complexify_mul complexify_star complexify_reflectionOperator)

open scoped ComplexOrder in
private theorem realRoot_iff_source (T : E →L[ℝ] E) :
    IsRealPrincipalUnitarySquareRoot (reflectionProduct U V) T ↔
      TauCeti.DavisKahan1970.IsRealPrincipalUnitarySquareRoot U V T := by
  constructor
  · intro h
    have hu := TauCeti.DavisKahan.complexify_mem_unitary h.unitary_mem
    refine ⟨hu, ?_, ?_⟩
    · rw [← complexify_mul, h.square_eq, complexify_mul,
        complexify_reflectionOperator, complexify_reflectionOperator]
    · apply TauCeti.DavisKahan.spectrum_re_nonneg_of_nonneg_add_star _ hu
      rw [← complexify_star, ← complexify_add, complexify_nonneg_iff]
      exact ContinuousLinearMap.nonneg_iff_isPositive.mpr h.hermitian_part_positive
  · rintro ⟨hu, hsq, hspec⟩
    refine ⟨TauCeti.DavisKahan.mem_unitary_of_complexify hu, ?_, ?_⟩
    · apply complexify_injective
      simpa only [reflectionProduct, complexify_mul, complexify_reflectionOperator] using hsq
    · let : IsStarNormal (complexify T) := isStarNormal_of_mem_unitary hu
      have hp := ContinuousLinearMap.nonneg_add_star_sub_smul_of_spectrum_re
        (complexify T) (a := 0) hspec
      apply ContinuousLinearMap.nonneg_iff_isPositive.mp
      rw [← complexify_nonneg_iff, complexify_add, complexify_star]
      simpa only [mul_zero, Complex.ofReal_zero, zero_smul, sub_zero] using hp

/-- DK-3.3-prop. -/
theorem proposition3_3_real_forward_separable [TopologicalSpace.SeparableSpace E]
    (T : E →L[ℝ] E)
    (hunitary : T ∈ unitary (E →L[ℝ] E))
    (hintertwines : T * U.starProjection = V.starProjection * T)
    (hsource_pos : (U.starProjection * T * U.starProjection).IsPositive)
    (hcomplement_pos : (Uᗮ.starProjection * T * Uᗮ.starProjection).IsPositive)
    (hcrossed : Uᗮ.starProjection * T * U.starProjection =
      -star (U.starProjection * T * Uᗮ.starProjection)) :
    IsRealPrincipalUnitarySquareRoot (reflectionProduct U V) T := by
  exact (realRoot_iff_source U V T).mpr
    (TauCeti.DavisKahan1970.proposition3_3_real_forward_separable
      U V T hunitary hintertwines hsource_pos hcomplement_pos hcrossed)

/-- DK-3.3-prop. -/
theorem proposition3_3_real_converse_separable [TopologicalSpace.SeparableSpace E]
    (T : E →L[ℝ] E)
    (hroot : IsRealPrincipalUnitarySquareRoot (reflectionProduct U V) T)
    (hcross : T '' ((U ⊓ Vᗮ : Submodule ℝ E) : Set E) =
      ((Uᗮ ⊓ V : Submodule ℝ E) : Set E)) :
    T ∈ unitary (E →L[ℝ] E) ∧
      T * U.starProjection = V.starProjection * T ∧
      (U.starProjection * T * U.starProjection).IsPositive ∧
      (Uᗮ.starProjection * T * Uᗮ.starProjection).IsPositive ∧
      Uᗮ.starProjection * T * U.starProjection =
        -star (U.starProjection * T * Uᗮ.starProjection) := by
  exact TauCeti.DavisKahan1970.proposition3_3_real_converse_separable
    U V T ((realRoot_iff_source U V T).mp hroot) hcross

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
  exact TauCeti.DavisKahan1970.proposition3_4_full_complex_separable
    U V W hunitary hintertwines hcrossed hsource_pos hcomplement_pos hcos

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
  exact TauCeti.DavisKahan1970.proposition3_4_full_real_separable
    U V W hunitary hintertwines hcrossed hsource_pos hcomplement_pos hcos

end Prop34Real

end DavisKahanStandalone
