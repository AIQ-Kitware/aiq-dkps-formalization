module

public import Challenge.DavisKahanSource.Geometry.RealizationVocabulary
public import Challenge.DavisKahanSource.Geometry.MultiplicityBridge
public import DavisKahan.Sources.DavisKahan1970.Section3Theorem31Realization
public import DavisKahan.Sources.DavisKahan1970.Section3Corollary31

/-! # Davis–Kahan 1970, Theorem 3.1 and Corollary 3.1, realization clauses -/

public section

noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower ContinuousLinearMap.instStarOrderedRingRCLike

open TauCeti.DavisKahan

section Model

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {Θ₀ : E →L[𝕜] E} {Θ₁ : F →L[𝕜] F}

private theorem sameMultiplicityAwayFromZero_source
    (hΘ₀ : IsSelfAdjoint Θ₀) (hΘ₁ : IsSelfAdjoint Θ₁)
    (hmult : SameMultiplicityAwayFromZero Θ₀ Θ₁) :
    TauCeti.DavisKahan1970.SameSpectralMultiplicityAwayFromZero hΘ₀ hΘ₁ := by
  have h := (sameSpectralMultiplicity_iff_source _ _).1 hmult
  change TauCeti.SameSpectralMultiplicity (Sylvester.compressOperator _ Θ₀)
    (Sylvester.compressOperator _ Θ₁) at h
  rw [Sylvester.compressOperator_eq_restrict_of_invariant _ _
      (TauCeti.DavisKahan1970.invariantFor_nonzeroPart hΘ₀),
    Sylvester.compressOperator_eq_restrict_of_invariant _ _
      (TauCeti.DavisKahan1970.invariantFor_nonzeroPart hΘ₁)] at h
  exact h

omit [CompleteSpace E] [CompleteSpace F] in
private theorem leftSummand_eq_source : leftSummand 𝕜 E F = sourceSubspace 𝕜 E F := by
  ext z
  rw [mem_sourceSubspace_iff]
  rfl

private theorem realizesAngleOperators_of_model (d : HalmosAngleDatum 𝕜 E F)
    (e : WithLp 2 (E × F) ≃ₗᵢ[𝕜] G) :
    RealizesAngleOperators G d.cos₀ d.sin₀ d.cos₁ d.sin₁ := by
  refine ⟨(leftSummand 𝕜 E F).map e.toLinearMap, d.targetSubspace.map e.toLinearMap,
    e, d.intertwiner, inferInstance, rfl, d.map_cos, d.map_sin, d.isometry_on_sin₀,
    d.coisometry_on_sin₁, ?_⟩
  intro x y
  rw [Submodule.starProjection_map_apply, e.symm_apply_apply, d.starProjection_targetSubspace_apply]

end Model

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
  obtain ⟨P, Q, d, hC₀, hS₀, hC₁, hS₁, e, _, _⟩ :=
    TauCeti.DavisKahan1970.theorem3_1_realization_sourceExact_complex hΘ₀ hΘ₁ hspec₀ hspec₁
      (sameMultiplicityAwayFromZero_source hΘ₀ hΘ₁ hmult) hdim
  simpa only [hC₀, hS₀, hC₁, hS₁] using realizesAngleOperators_of_model d e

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
  obtain ⟨P, Q, d, hC₀, hS₀, hC₁, hS₁, e, _, _⟩ :=
    TauCeti.DavisKahan1970.theorem3_1_realization_sourceExact_real hΘ₀ hΘ₁ hspec₀ hspec₁
      (sameMultiplicityAwayFromZero_source hΘ₀ hΘ₁ hmult) hdim
  simpa only [hC₀, hS₀, hC₁, hS₁] using realizesAngleOperators_of_model d e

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
  dsimp only
  obtain ⟨hcompact, hlist, hcommon, hexterior⟩ :=
    TauCeti.DavisKahan1970.corollary3_1_realization_zeroMultiplicity_sourceScope
      𝕜 θ Z₀ Z₁ hθ0 hθ2 hanti hlim hne
  refine ⟨sourceSubspace 𝕜 _ _, (angleSequenceZeroDatum 𝕜 θ Z₀ Z₁).targetSubspace,
    inferInstance, inferInstance, leftSummand_eq_source.symm, hcompact,
    fun n => congrFun hlist n, ?_, ?_⟩
  · let P := sourceSubspace 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
        (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁))
    let Q := (angleSequenceZeroDatum 𝕜 θ Z₀ Z₁).targetSubspace
    change SetLike.coe (halmosCommonPart P Q) = _
    rw [hcommon]
    ext z
    simp only [SetLike.mem_coe, Submodule.mem_map, Submodule.mem_top, true_and, Set.mem_range]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, rfl⟩
  · let P := sourceSubspace 𝕜 (WithLp 2 (AngleSequenceSpace 𝕜 × Z₀))
        (WithLp 2 (AngleSequenceSpace 𝕜 × Z₁))
    let Q := (angleSequenceZeroDatum 𝕜 θ Z₀ Z₁).targetSubspace
    change SetLike.coe (halmosExteriorPart P Q) = _
    rw [hexterior]
    ext z
    simp only [SetLike.mem_coe, Submodule.mem_map, Submodule.mem_top, true_and, Set.mem_range]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, rfl⟩

end DavisKahanStandalone
