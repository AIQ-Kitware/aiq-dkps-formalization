module

public import Challenge.DavisKahanSource.NormEstimates.RotationSylvesterVocabulary
public import Challenge.DavisKahanSource.HeadlineSine.Leaderboard
public import DavisKahan.Sources.DavisKahan1970.Section456WhereDefinedNorms
public import DavisKahan.Sources.DavisKahan1970.Section4DirectRotationSource
public import DavisKahan.Sources.DavisKahan1970.Section5BanachSylvester

/-! # Direct-rotation displacement and ordered Sylvester estimates -/

public section

namespace DavisKahanStandalone

open scoped InnerProductSpace

universe u v

private theorem isPositiveDirectRotation_toSource
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {U V : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] {D : H →L[𝕜] H}
    (hD : IsPositiveDirectRotation U V D) : TauCeti.DavisKahan.IsSourceDirectRotation U V D := by
  refine ⟨⟨hD.unitary_mem, hD.intertwines, ?_, ?_, hD.crossed_blocks⟩,
    hD.source_compression_positive.isSelfAdjoint, hD.complement_compression_positive.isSelfAdjoint⟩
  · intro x
    rw [inner_re_symm]
    exact (ContinuousLinearMap.isPositive_def'.1 hD.source_compression_positive).2 x
  · intro x
    rw [inner_re_symm]
    exact (ContinuousLinearMap.isPositive_def'.1 hD.complement_compression_positive).2 x

section Complex

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- DK-4.1-prop. -/
theorem proposition4_1_directRotation_sourceExact_complex
    [TopologicalSpace.SeparableSpace H]
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (principalSineBlock U V))
    (D : H →L[ℂ] H) (hD : IsPositiveDirectRotation U V D)
    (W : H →L[ℂ] H) (hWunitary : W ∈ unitary (H →L[ℂ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    (∃ v : {n : ℕ // 0 < principalSine U V n} → U,
        Orthonormal ℂ v ∧
          ∀ n : {n : ℕ // 0 < principalSine U V n},
            principalAngle U V (n : ℕ) ≤
              @InnerProductGeometry.angle H _ (InnerProductSpace.rclikeToReal ℂ H)
                (v n : H) (W (v n : H))) ∧
      (∀ n : ℕ,
        (((1 - D) ∘L U.starProjection).singularValue n : ℝ) =
          2 * Real.sin (principalAngle U V n / 2)) ∧
      ∀ n : ℕ,
        (((1 - D) ∘L U.starProjection).singularValue n : ℝ) ≤
          (((1 - W) ∘L U.starProjection).singularValue n : ℝ) := by
  simpa only [TauCeti.vectorAngle_eq_angle_rclikeToReal, TauCeti.principalAngleSequence,
    TauCeti.principalSineSequence, TauCeti.principalSineOperator, principalAngle,
    principalSine, principalSineBlock]
    using TauCeti.DavisKahan1970.proposition4_1_directRotation_sourceExact_complex
      U V hcompact D (isPositiveDirectRotation_toSource hD) W hWunitary hWmap

/-- DK-4.1-cor. -/
theorem corollary4_1_directRotation_whereDefinedUIN_complex
    [TopologicalSpace.SeparableSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (principalSineBlock U V))
    (D : H →L[ℂ] H) (hD : IsPositiveDirectRotation U V D)
    (W : H →L[ℂ] H) (hWunitary : W ∈ unitary (H →L[ℂ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    N.Mem ((1 - D) ∘L U.starProjection) → N.Mem ((1 - W) ∘L U.starProjection) →
      N.gaugeReal ((1 - D) ∘L U.starProjection) ≤
        N.gaugeReal ((1 - W) ∘L U.starProjection) := by
  exact TauCeti.DavisKahan1970.corollary4_1_directRotation_whereDefinedUIN_complex
    N.toSource U V hcompact D (isPositiveDirectRotation_toSource hD) W hWunitary hWmap

/-- DK-4.3-prop. -/
theorem proposition4_3_directRotation_whereDefinedUIN_complex
    [TopologicalSpace.SeparableSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (principalSineBlock U V))
    (D : H →L[ℂ] H) (hD : IsPositiveDirectRotation U V D)
    (W : H →L[ℂ] H) (hWunitary : W ∈ unitary (H →L[ℂ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    N.Mem ((1 - star D) * (1 - D)) → N.Mem ((1 - star W) * (1 - W)) →
      N.gaugeReal ((1 - star D) * (1 - D)) ≤ N.gaugeReal ((1 - star W) * (1 - W)) := by
  exact TauCeti.DavisKahan1970.proposition4_3_directRotation_whereDefinedUIN_complex
    N.toSource U V hcompact D (isPositiveDirectRotation_toSource hD) W hWunitary hWmap

/-- DK-5.2-thm. -/
theorem theorem5_2_whereDefinedUIN_complex
    {E F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ) {A : E →ₗ.[ℂ] E} {B : F →ₗ.[ℂ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {X R : F →L[ℂ] E} {c δ : ℝ} (hδ : 0 < δ)
    (hAlow : ∀ x : A.domain, (c + δ) * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_ℂ)
    (hBhigh : ∀ x : B.domain, RCLike.re ⟪B x, (x : F)⟫_ℂ ≤ c * ‖(x : F)‖ ^ 2)
    (hsyl : _root_.LinearPMap.SylvesterEquation A B X R) :
    N.Mem X → N.Mem R →
      δ * N.gaugeReal X ≤ N.gaugeReal R := by
  exact TauCeti.DavisKahan1970.theorem5_2_whereDefinedUIN_complex
    N.toSource hA hB hδ (TauCeti.LinearPMap.semiboundedBelow_iff _ _ |>.2 hAlow)
    (TauCeti.LinearPMap.semiboundedAbove_iff _ _ |>.2 hBhigh) hsyl

end Complex

section Real

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- DK-4.1-prop. -/
theorem proposition4_1_directRotation_sourceExact_real
    [TopologicalSpace.SeparableSpace H]
    (U V : Submodule ℝ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (principalSineBlock U V))
    (D : H →L[ℝ] H) (hD : IsPositiveDirectRotation U V D)
    (W : H →L[ℝ] H) (hWunitary : W ∈ unitary (H →L[ℝ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    (∃ v : {n : ℕ // 0 < principalSine U V n} → U,
        Orthonormal ℝ v ∧
          ∀ n : {n : ℕ // 0 < principalSine U V n},
            principalAngle U V (n : ℕ) ≤
              InnerProductGeometry.angle (v n : H) (W (v n : H))) ∧
      (∀ n : ℕ,
        (((1 - D) ∘L U.starProjection).singularValue n : ℝ) =
          2 * Real.sin (principalAngle U V n / 2)) ∧
      ∀ n : ℕ,
        (((1 - D) ∘L U.starProjection).singularValue n : ℝ) ≤
          (((1 - W) ∘L U.starProjection).singularValue n : ℝ) := by
  simpa only [TauCeti.vectorAngle_real_eq_angle, TauCeti.principalAngleSequence,
    TauCeti.principalSineSequence, TauCeti.principalSineOperator, principalAngle,
    principalSine, principalSineBlock]
    using TauCeti.DavisKahan1970.proposition4_1_directRotation_sourceExact_real
      U V hcompact D (isPositiveDirectRotation_toSource hD) W hWunitary hWmap

/-- DK-4.1-cor. -/
theorem corollary4_1_directRotation_whereDefinedUIN_real
    [TopologicalSpace.SeparableSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (U V : Submodule ℝ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (principalSineBlock U V))
    (D : H →L[ℝ] H) (hD : IsPositiveDirectRotation U V D)
    (W : H →L[ℝ] H) (hWunitary : W ∈ unitary (H →L[ℝ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    N.Mem ((1 - D) ∘L U.starProjection) → N.Mem ((1 - W) ∘L U.starProjection) →
      N.gaugeReal ((1 - D) ∘L U.starProjection) ≤
        N.gaugeReal ((1 - W) ∘L U.starProjection) := by
  exact TauCeti.DavisKahan1970.corollary4_1_directRotation_whereDefinedUIN_real
    N.toSource U V hcompact D (isPositiveDirectRotation_toSource hD) W hWunitary hWmap

/-- DK-4.3-prop. -/
theorem proposition4_3_directRotation_whereDefinedUIN_real
    [TopologicalSpace.SeparableSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (U V : Submodule ℝ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (principalSineBlock U V))
    (D : H →L[ℝ] H) (hD : IsPositiveDirectRotation U V D)
    (W : H →L[ℝ] H) (hWunitary : W ∈ unitary (H →L[ℝ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    N.Mem ((1 - star D) * (1 - D)) → N.Mem ((1 - star W) * (1 - W)) →
      N.gaugeReal ((1 - star D) * (1 - D)) ≤ N.gaugeReal ((1 - star W) * (1 - W)) := by
  exact TauCeti.DavisKahan1970.proposition4_3_directRotation_whereDefinedUIN_real
    N.toSource U V hcompact D (isPositiveDirectRotation_toSource hD) W hWunitary hWmap

/-- DK-5.2-thm. -/
theorem theorem5_2_whereDefinedUIN_real
    {E F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ) {A : E →ₗ.[ℝ] E} {B : F →ₗ.[ℝ] F}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {X R : F →L[ℝ] E} {c δ : ℝ} (hδ : 0 < δ)
    (hAlow : ∀ x : A.domain, (c + δ) * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_ℝ)
    (hBhigh : ∀ x : B.domain, RCLike.re ⟪B x, (x : F)⟫_ℝ ≤ c * ‖(x : F)‖ ^ 2)
    (hsyl : _root_.LinearPMap.SylvesterEquation A B X R) :
    N.Mem X → N.Mem R →
      δ * N.gaugeReal X ≤ N.gaugeReal R := by
  exact TauCeti.DavisKahan1970.theorem5_2_whereDefinedUIN_real
    N.toSource hA hB hδ (TauCeti.LinearPMap.semiboundedBelow_iff _ _ |>.2 hAlow)
    (TauCeti.LinearPMap.semiboundedAbove_iff _ _ |>.2 hBhigh) hsyl

end Real

section Banach

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- DK-5.1-thm. -/
theorem theorem5_1_banach_sylvester_banachScope
    [CompleteSpace X] [CompleteSpace Y]
    (N : CompatibleCrossOperatorNorm (𝕜 := 𝕜) (X := X) (Y := Y))
    (A Ainv : Y →L[𝕜] Y) (B : X →L[𝕜] X)
    (T C : X →L[𝕜] Y) {gamma delta : ℝ}
    (hgamma : 0 ≤ gamma) (hdelta : 0 < delta)
    (hB : ‖B‖ ≤ gamma)
    (hAinv_left : Ainv ∘L A = ContinuousLinearMap.id 𝕜 Y)
    (hAinv_right : A ∘L Ainv = ContinuousLinearMap.id 𝕜 Y)
    (hAinv_norm : ‖Ainv‖ ≤ (gamma + delta)⁻¹)
    (hEq : A ∘L T - T ∘L B = C) :
    delta * N T ≤ N C := by
  exact TauCeti.DavisKahan1970.theorem5_1_banach_sylvester_banachScope
    ⟨N.toFun, N.nonneg, N.eq_zero, N.smul, N.triangle, N.compatible⟩
    A Ainv B T C hgamma hdelta hB hAinv_left hAinv_right hAinv_norm hEq

end Banach

end DavisKahanStandalone
