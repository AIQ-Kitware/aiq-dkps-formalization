module

public import Challenge.DavisKahanSource.Geometry.AngleVocabulary
public import DavisKahan.Sources.DavisKahan1970.SeparableSourceScope

/-! # The operator-angle and reversal statements -/

public section

namespace DavisKahanStandalone

open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

variable (U V : Submodule 𝕜 H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

private theorem ambientAngle_eq_source :
    ambientAngle U V = TauCeti.DavisKahan1970.proposition3_5_angleOperator U V := by
  rw [ambientAngle, Submodule.sinAngleOperator_def]
  rfl

private theorem completedDirectRotation_eq_source
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V) :
    completedDirectRotation U V J = TauCeti.DavisKahan.nonacuteDirectRotation U V J :=
  rfl

private theorem completedQuarterTurn_eq_source
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V) :
    completedQuarterTurn U V J = TauCeti.DavisKahan1970.corollary3_2_nonacuteQuarterTurn U V J := by
  rw [completedQuarterTurn, completedDirectRotation_eq_source U V, ambientAngle_eq_source U V]
  rfl

omit [CompleteSpace H] [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] in
private theorem reverseDefectIsometry_eq_source
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V) :
    reverseDefectIsometry U V J = TauCeti.DavisKahan.swapCrossedDefectEquiv U V J :=
  rfl

/-- DK-3.5-prop. -/
theorem proposition3_5_commutations_separable [TopologicalSpace.SeparableSpace H]
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V) :
    Commute (ambientAngle U V) (U.starProjection) ∧
      Commute (ambientAngle U V) (V.starProjection) ∧
      Commute (ambientAngle U V) (completedQuarterTurn U V J) ∧
      Commute (ambientAngle U V) (completedDirectRotation U V J) := by
  rw [ambientAngle_eq_source U V, completedQuarterTurn_eq_source U V,
    completedDirectRotation_eq_source U V]
  exact TauCeti.DavisKahan1970.proposition3_5_commutations_separable U V J

/-- DK-3.5-prop. -/
theorem proposition3_5_eigenvector_angle_separable [TopologicalSpace.SeparableSpace H]
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V)
    {x : H} (hx0 : x ≠ 0) {θ : ℝ}
    (hx : ambientAngle U V x = ((θ : ℝ) : 𝕜) • x) :
    @InnerProductGeometry.angle H _ (InnerProductSpace.rclikeToReal 𝕜 H)
      x (completedDirectRotation U V J x) = θ := by
  rw [ambientAngle_eq_source U V] at hx
  rw [completedDirectRotation_eq_source U V]
  rw [← TauCeti.vectorAngle_eq_angle_rclikeToReal]
  exact TauCeti.DavisKahan1970.proposition3_5_eigenvector_angle_separable U V J hx0 hx

/-- DK-3.5-prop. -/
theorem proposition3_5_angleEigenspace_uniqueMaximal_separable [TopologicalSpace.SeparableSpace H]
    (hacute : Submodule.IsAcute U V) {θ : ℝ}
    (hθ : Module.End.HasEigenvalue (ambientAngle U V).toLinearMap
      ((θ : ℝ) : 𝕜)) :
    IsFixedCosineReducingSubspace U V
        (Module.End.eigenspace (ambientAngle U V).toLinearMap ((θ : ℝ) : 𝕜)) (Real.cos θ) ∧
      ∀ M : Submodule 𝕜 H,
        IsFixedCosineReducingSubspace U V M (Real.cos θ) →
          M ≤ Module.End.eigenspace (ambientAngle U V).toLinearMap ((θ : ℝ) : 𝕜) := by
  rw [ambientAngle_eq_source U V] at hθ ⊢
  exact TauCeti.DavisKahan1970.proposition3_5_angleEigenspace_uniqueMaximal_separable U V hacute hθ

/-- DK-3.2-cor. -/
theorem corollary3_2_separable [TopologicalSpace.SeparableSpace H]
    (J : sourceDefect U V ≃ₗᵢ[𝕜] targetDefect U V) :
    ambientAngle V U = ambientAngle U V ∧
      completedQuarterTurn V U (reverseDefectIsometry U V J) =
        -completedQuarterTurn U V J ∧
      completedDirectRotation V U (reverseDefectIsometry U V J) =
        star (completedDirectRotation U V J) := by
  rw [ambientAngle_eq_source U V, ambientAngle_eq_source V U,
    completedQuarterTurn_eq_source U V, completedQuarterTurn_eq_source V U,
    completedDirectRotation_eq_source U V, completedDirectRotation_eq_source V U,
    reverseDefectIsometry_eq_source U V]
  exact TauCeti.DavisKahan1970.corollary3_2_separable U V J

end DavisKahanStandalone

namespace DavisKahanStandalone

open scoped InnerProductSpace

section Prop42

universe v

/-- DK-4.2-prop. -/
theorem proposition4_2_compact_nonacute_separable {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (U V : Submodule ℂ H) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (principalSineBlock U V))
    (hcrossed : CrossedDefectsEquivalent U V)
    {ι : Type v} (b : HilbertBasis ι ℂ U)
    (W : H →L[ℂ] H) (hWunitary : W ∈ unitary (H →L[ℂ] H))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    (∑' n : ℕ, ENNReal.ofReal
        (((principalSineBlock U V).singularValue n : ℝ)) ^ 2) ≤
      ∑' i, ENNReal.ofReal
        (1 - (RCLike.re ⟪((b i : U) : H), W ((b i : U) : H)⟫_ℂ) ^ 2) := by
  have h := TauCeti.DavisKahan1970.proposition4_2_compact_nonacute_separable
    U V hcompact hcrossed b W hWunitary hWmap
  rw [TauCeti.tsum_sq_sin_principalAngleSequence_eq_tsum_sq_principalSineSequence] at h
  exact h

/-- DK-4.2-prop. -/
theorem proposition4_2_compact_nonacute_real_separable {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hcompact : IsCompactOperator (principalSineBlock U V))
    (hcrossed : CrossedDefectsEquivalent U V)
    {ι : Type v} (b : HilbertBasis ι ℝ U) (W : E →L[ℝ] E)
    (hWunitary : W ∈ unitary (E →L[ℝ] E))
    (hWmap : W * U.starProjection = V.starProjection * W) :
    (∑' n : ℕ, ENNReal.ofReal
        (((principalSineBlock U V).singularValue n : ℝ)) ^ 2) ≤
      ∑' i, ENNReal.ofReal
        (1 - ⟪((b i : U) : E), W ((b i : U) : E)⟫_ℝ ^ 2) := by
  have h := TauCeti.DavisKahan1970.proposition4_2_compact_nonacute_real_separable
    U V hcompact hcrossed b W hWunitary hWmap
  rw [TauCeti.tsum_sq_sin_principalAngleSequence_eq_tsum_sq_principalSineSequence] at h
  exact h

end Prop42

end DavisKahanStandalone
