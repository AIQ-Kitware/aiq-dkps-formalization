module

public import Challenge.DavisKahanSource.Geometry.RealizationVocabulary

/-! # Davis–Kahan 1970, Theorem 3.1 and Corollary 3.1, realization clauses -/

public section

set_option warn.sorry false

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower ContinuousLinearMap.instStarOrderedRingRCLike

variable {A₀ A₁ H : Type*}
  [NormedAddCommGroup A₀] [CompleteSpace A₀]
  [NormedAddCommGroup A₁] [CompleteSpace A₁]
  [NormedAddCommGroup H] [CompleteSpace H]

/-- DK-3.1-thm, realization over `ℂ`. -/
theorem theorem3_1_realization_sourceExact_complex
    [InnerProductSpace ℂ A₀] [InnerProductSpace ℂ A₁] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H]
    {Θ₀ : A₀ →L[ℂ] A₀} {Θ₁ : A₁ →L[ℂ] A₁}
    (hΘ₀ : IsSelfAdjoint Θ₀) (hΘ₁ : IsSelfAdjoint Θ₁)
    (hspec₀ : spectrum ℝ Θ₀ ⊆ Set.Icc 0 (Real.pi / 2))
    (hspec₁ : spectrum ℝ Θ₁ ⊆ Set.Icc 0 (Real.pi / 2))
    (hmult : SameMultiplicityAwayFromZero Θ₀ Θ₁)
    (hdim : Nonempty (WithLp 2 (A₀ × A₁) ≃ₗᵢ[ℂ] H)) :
    RealizesAngleOperators H (cfc Real.cos Θ₀) (cfc Real.sin Θ₀)
      (cfc Real.cos Θ₁) (cfc Real.sin Θ₁) := by
  sorry

/-- DK-3.1-thm, realization over `ℝ`. -/
theorem theorem3_1_realization_sourceExact_real
    [InnerProductSpace ℝ A₀] [InnerProductSpace ℝ A₁] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H]
    {Θ₀ : A₀ →L[ℝ] A₀} {Θ₁ : A₁ →L[ℝ] A₁}
    (hΘ₀ : IsSelfAdjoint Θ₀) (hΘ₁ : IsSelfAdjoint Θ₁)
    (hspec₀ : spectrum ℝ Θ₀ ⊆ Set.Icc 0 (Real.pi / 2))
    (hspec₁ : spectrum ℝ Θ₁ ⊆ Set.Icc 0 (Real.pi / 2))
    (hmult : SameMultiplicityAwayFromZero Θ₀ Θ₁)
    (hdim : Nonempty (WithLp 2 (A₀ × A₁) ≃ₗᵢ[ℝ] H)) :
    RealizesAngleOperators H (cfc Real.cos Θ₀) (cfc Real.sin Θ₀)
      (cfc Real.cos Θ₁) (cfc Real.sin Θ₁) := by
  sorry

/-- DK-3.1-cor, realize a prescribed positive angle list and the two zero-angle spaces. -/
theorem corollary3_1_realization_zeroMultiplicity_sourceScope (𝕜 : Type*) [RCLike 𝕜]
    (θ : ℕ → ℝ)
    (Z₀ : Type*) [NormedAddCommGroup Z₀] [InnerProductSpace 𝕜 Z₀] [CompleteSpace Z₀]
    [TopologicalSpace.SeparableSpace Z₀]
    (Z₁ : Type*) [NormedAddCommGroup Z₁] [InnerProductSpace 𝕜 Z₁] [CompleteSpace Z₁]
    [TopologicalSpace.SeparableSpace Z₁]
    (hθ0 : ∀ n, 0 ≤ θ n) (hθ2 : ∀ n, θ n ≤ Real.pi / 2) (hanti : Antitone θ)
    (hlim : Filter.Tendsto θ Filter.atTop (nhds 0)) (hne : ∀ n, θ n ≠ 0) :
    let L := lp (fun _ : ℕ => 𝕜) 2
    let E := WithLp 2 (L × Z₀)
    let F := WithLp 2 (L × Z₁)
    ∃ (P Q : Submodule 𝕜 (WithLp 2 (E × F)))
        (hP : P.HasOrthogonalProjection) (hQ : Q.HasOrthogonalProjection),
      letI := hP
      letI := hQ
      let B := P.starProjection ∘L (1 - Q.starProjection) ∘L P.starProjection
      P = leftSummand 𝕜 E F ∧ IsCompactOperator B ∧
        (∀ n, (B.singularValue n : ℝ) = Real.sin (θ n) ^ 2) ∧
        (↑(P ⊓ Q) : Set (WithLp 2 (E × F))) =
          Set.range (fun z : Z₀ => WithLp.toLp 2 (WithLp.toLp 2 ((0 : L), z), (0 : F))) ∧
        (↑(Pᗮ ⊓ Qᗮ) : Set (WithLp 2 (E × F))) =
          Set.range (fun z : Z₁ => WithLp.toLp 2 ((0 : E), WithLp.toLp 2 ((0 : L), z))) := by
  sorry

end DavisKahanStandalone
