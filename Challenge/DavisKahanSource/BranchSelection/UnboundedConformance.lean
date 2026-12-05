module

public import Challenge.DavisKahanSource.BranchSelection.Vocabulary

/-! # Davis–Kahan 1970, the unbounded spectral branch and its angle estimates -/

public section

set_option warn.sorry false

namespace DavisKahanStandalone

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

universe v

section

variable {Hc : Type v} [NormedAddCommGroup Hc] [InnerProductSpace ℂ Hc]
  [CompleteSpace Hc]
variable {A : Hc →ₗ.[ℂ] Hc} {Hop : Hc →L[ℂ] Hc} {P : Submodule ℂ Hc}
  [P.HasOrthogonalProjection] {alpha delta : ℝ}

/-- DK-8.1-thm. -/
theorem theorem8_1_maximalAngle_le_iff_blockPlacement_unbounded_complex
    [TopologicalSpace.SeparableSpace Hc]
    (hA : IsSelfAdjoint A) (hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hPlow : FormUpperBound
      (reducingRestriction A P hPred) alpha)
    (hPhigh : FormLowerBound
      (reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (hdelta : 0 < delta)
    (Q : Submodule ℂ Hc) [Q.HasOrthogonalProjection]
    (hQred : _root_.LinearPMap.IsReducing (Hop.toLinearMap +ᵥ A) Q)
    (_hcross : CrossedDefectsEquivalent P Q) :
    maximalAngle P Q ≤ Real.pi / 4 ↔
      (FormUpperBound
          (reducingRestriction
            (Hop.toLinearMap +ᵥ A) Q hQred) alpha ∧
        FormLowerBound
          (reducingRestriction
            (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal)
          (alpha + delta)) := by
  sorry

end

section

variable {Hc : Type v} [NormedAddCommGroup Hc] [InnerProductSpace ℂ Hc]
  [CompleteSpace Hc]
variable {A : Hc →ₗ.[ℂ] Hc} {Hop : Hc →L[ℂ] Hc} {P : Submodule ℂ Hc}
  [P.HasOrthogonalProjection] {alpha delta : ℝ}

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerCompressionRepulsion_sourceExact_unbounded_complex
    [TopologicalSpace.SeparableSpace Hc]
    (_hA : IsSelfAdjoint A) (_hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (_hPlow : FormUpperBound
      (reducingRestriction A P hPred) alpha)
    (_hPhigh : FormLowerBound
      (reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (_hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (_hdelta : 0 < delta)
    (Q : Submodule ℂ Hc) [Q.HasOrthogonalProjection]
    (hQred : _root_.LinearPMap.IsReducing (Hop.toLinearMap +ᵥ A) Q)
    (_hQlow : FormUpperBound
      (reducingRestriction
        (Hop.toLinearMap +ᵥ A) Q hQred) alpha)
    (hQhigh : FormLowerBound
      (reducingRestriction
        (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal) (alpha + delta))
    (_hQangle : maximalAngle P Q ≤ Real.pi / 4)
    (_hcross : CrossedDefectsEquivalent P Q)
    (x : (Hop.toLinearMap +ᵥ A).domain) (hx : (x : Hc) ∈ P) :
    (alpha + delta) * ‖(x : Hc)‖ ^ 2 - RCLike.re ⟪A ⟨(x : Hc), x.2⟩, (x : Hc)⟫_ℂ ≤
      (alpha + delta) * ‖Q.starProjection (x : Hc)‖ ^ 2
        - RCLike.re ⟪(Hop.toLinearMap +ᵥ A)
            ⟨Q.starProjection (x : Hc), hQred.starProjection_mem_domain x.property⟩,
          Q.starProjection (x : Hc)⟫_ℂ := by
  sorry

end

section

variable {Hc : Type v} [NormedAddCommGroup Hc] [InnerProductSpace ℂ Hc]
  [CompleteSpace Hc]
variable {A : Hc →ₗ.[ℂ] Hc} {Hop : Hc →L[ℂ] Hc} {P : Submodule ℂ Hc}
  [P.HasOrthogonalProjection] {alpha delta : ℝ}

/-- DK-8.1-thm. -/
theorem theorem8_1_exists_branch_withCompression_unbounded_complex
    [TopologicalSpace.SeparableSpace Hc]
    (hA : IsSelfAdjoint A) (hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hPlow : FormUpperBound
      (reducingRestriction A P hPred) alpha)
    (hPhigh : FormLowerBound
      (reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (hdelta : 0 < delta) :
    ∃ (Q : Submodule ℂ Hc) (hQinst : Q.HasOrthogonalProjection),
      haveI := hQinst
      ∃ hQred : _root_.LinearPMap.IsReducing
          (Hop.toLinearMap +ᵥ A) Q,
        (FormUpperBound
            (reducingRestriction
              (Hop.toLinearMap +ᵥ A) Q hQred) alpha ∧
          FormLowerBound
            (reducingRestriction
              (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal)
            (alpha + delta) ∧
          maximalAngle P Q ≤ Real.pi / 4) ∧
        (∀ x : (Hop.toLinearMap +ᵥ A).domain, (x : Hc) ∈ Pᗮ →
          RCLike.re ⟪A ⟨(x : Hc), x.2⟩, (x : Hc)⟫_ℂ - alpha * ‖(x : Hc)‖ ^ 2 ≤
            RCLike.re ⟪(Hop.toLinearMap +ᵥ A)
                ⟨Qᗮ.starProjection (x : Hc), hQred.orthogonal.starProjection_mem_domain x.property⟩,
              Qᗮ.starProjection (x : Hc)⟫_ℂ
              - alpha * ‖Qᗮ.starProjection (x : Hc)‖ ^ 2) ∧
        (∀ x : (Hop.toLinearMap +ᵥ A).domain, (x : Hc) ∈ P →
          (alpha + delta) * ‖(x : Hc)‖ ^ 2 - RCLike.re ⟪A ⟨(x : Hc), x.2⟩, (x : Hc)⟫_ℂ ≤
            (alpha + delta) * ‖Q.starProjection (x : Hc)‖ ^ 2
              - RCLike.re ⟪(Hop.toLinearMap +ᵥ A)
                  ⟨Q.starProjection (x : Hc), hQred.starProjection_mem_domain x.property⟩,
                Q.starProjection (x : Hc)⟫_ℂ) := by
  sorry

end

section

variable {Er : Type v} [NormedAddCommGroup Er] [InnerProductSpace ℝ Er]
  [CompleteSpace Er]
variable {A : Er →ₗ.[ℝ] Er} {Hop : Er →L[ℝ] Er} {P : Submodule ℝ Er}
  [P.HasOrthogonalProjection] {alpha delta : ℝ}

/-- DK-8.1-thm. -/
theorem theorem8_1_maximalAngle_le_iff_blockPlacement_unbounded_real
    [TopologicalSpace.SeparableSpace Er]
    (hA : IsSelfAdjoint A) (hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hPlow : FormUpperBound
      (reducingRestriction A P hPred) alpha)
    (hPhigh : FormLowerBound
      (reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (hdelta : 0 < delta)
    (Q : Submodule ℝ Er) [Q.HasOrthogonalProjection]
    (hQred : _root_.LinearPMap.IsReducing (Hop.toLinearMap +ᵥ A) Q)
    (_hcross : CrossedDefectsEquivalent P Q) :
    maximalAngle P Q ≤ Real.pi / 4 ↔
      (FormUpperBound
          (reducingRestriction
            (Hop.toLinearMap +ᵥ A) Q hQred) alpha ∧
        FormLowerBound
          (reducingRestriction
            (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal)
          (alpha + delta)) := by
  sorry

end

section

variable {Er : Type v} [NormedAddCommGroup Er] [InnerProductSpace ℝ Er]
  [CompleteSpace Er]
variable {A : Er →ₗ.[ℝ] Er} {Hop : Er →L[ℝ] Er} {P : Submodule ℝ Er}
  [P.HasOrthogonalProjection] {alpha delta : ℝ}

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerCompressionRepulsion_sourceExact_unbounded_real
    [TopologicalSpace.SeparableSpace Er]
    (_hA : IsSelfAdjoint A) (_hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (_hPlow : FormUpperBound
      (reducingRestriction A P hPred) alpha)
    (_hPhigh : FormLowerBound
      (reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (_hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (_hdelta : 0 < delta)
    (Q : Submodule ℝ Er) [Q.HasOrthogonalProjection]
    (hQred : _root_.LinearPMap.IsReducing (Hop.toLinearMap +ᵥ A) Q)
    (_hQlow : FormUpperBound
      (reducingRestriction
        (Hop.toLinearMap +ᵥ A) Q hQred) alpha)
    (hQhigh : FormLowerBound
      (reducingRestriction
        (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal) (alpha + delta))
    (_hQangle : maximalAngle P Q ≤ Real.pi / 4)
    (_hcross : CrossedDefectsEquivalent P Q)
    (x : (Hop.toLinearMap +ᵥ A).domain) (hx : (x : Er) ∈ P) :
    (alpha + delta) * ‖(x : Er)‖ ^ 2 - ⟪A ⟨(x : Er), x.2⟩, (x : Er)⟫_ℝ ≤
      (alpha + delta) * ‖Q.starProjection (x : Er)‖ ^ 2
        - ⟪(Hop.toLinearMap +ᵥ A)
            ⟨Q.starProjection (x : Er), hQred.starProjection_mem_domain x.property⟩,
          Q.starProjection (x : Er)⟫_ℝ := by
  sorry

end

section

variable {Er : Type v} [NormedAddCommGroup Er] [InnerProductSpace ℝ Er]
  [CompleteSpace Er]
variable {A : Er →ₗ.[ℝ] Er} {Hop : Er →L[ℝ] Er} {P : Submodule ℝ Er}
  [P.HasOrthogonalProjection] {alpha delta : ℝ}

/-- DK-8.1-thm. -/
theorem theorem8_1_exists_branch_withCompression_unbounded_real
    [TopologicalSpace.SeparableSpace Er]
    (hA : IsSelfAdjoint A) (hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hPlow : FormUpperBound
      (reducingRestriction A P hPred) alpha)
    (hPhigh : FormLowerBound
      (reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (hdelta : 0 < delta) :
    ∃ (Q : Submodule ℝ Er) (hQinst : Q.HasOrthogonalProjection),
      haveI := hQinst
      ∃ hQred : _root_.LinearPMap.IsReducing
          (Hop.toLinearMap +ᵥ A) Q,
        (FormUpperBound
            (reducingRestriction
              (Hop.toLinearMap +ᵥ A) Q hQred) alpha ∧
          FormLowerBound
            (reducingRestriction
              (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal)
            (alpha + delta) ∧
          maximalAngle P Q ≤ Real.pi / 4) ∧
        (∀ x : (Hop.toLinearMap +ᵥ A).domain, (x : Er) ∈ Pᗮ →
          ⟪A ⟨(x : Er), x.2⟩, (x : Er)⟫_ℝ - alpha * ‖(x : Er)‖ ^ 2 ≤
            ⟪(Hop.toLinearMap +ᵥ A)
                ⟨Qᗮ.starProjection (x : Er), hQred.orthogonal.starProjection_mem_domain x.property⟩,
              Qᗮ.starProjection (x : Er)⟫_ℝ
              - alpha * ‖Qᗮ.starProjection (x : Er)‖ ^ 2) ∧
        (∀ x : (Hop.toLinearMap +ᵥ A).domain, (x : Er) ∈ P →
          (alpha + delta) * ‖(x : Er)‖ ^ 2 - ⟪A ⟨(x : Er), x.2⟩, (x : Er)⟫_ℝ ≤
            (alpha + delta) * ‖Q.starProjection (x : Er)‖ ^ 2
              - ⟪(Hop.toLinearMap +ᵥ A)
                  ⟨Q.starProjection (x : Er), hQred.starProjection_mem_domain x.property⟩,
                Q.starProjection (x : Er)⟫_ℝ) := by
  sorry

end

/-- DK-8.2-thm. -/
theorem theorem8_2_perturbation_whereDefinedUIN_unbounded_complex
    {Hc : Type v} [NormedAddCommGroup Hc] [InnerProductSpace ℂ Hc] [CompleteSpace Hc]
    [TopologicalSpace.SeparableSpace Hc]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    {A : Hc →ₗ.[ℂ] Hc} (hA : IsSelfAdjoint A)
    (Hop : Hc →L[ℂ] Hc) (hHop : Hop.IsSymmetric)
    {P Q : Submodule ℂ Hc} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    {alpha beta delta : ℝ} (hdelta : 0 < delta) (hab : beta ≤ alpha)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hQred : _root_.LinearPMap.IsReducing
      (Hop.toLinearMap +ᵥ A) Q)
    (hQspec : _root_.LinearPMap.realSpectrum
      ((Hop.toLinearMap +ᵥ A).restrict
        (_root_.LinearPMap.isInvariant_iff.mp hQred.isInvariant))
      ⊆ Set.Icc beta alpha)
    (hQperp : _root_.LinearPMap.realSpectrum
      ((Hop.toLinearMap +ᵥ A).restrict
        (_root_.LinearPMap.isInvariant_iff.mp hQred.orthogonal.isInvariant))
        ⊆ exterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : CrossedDefectsEquivalent P Q)
    (hsmall : ‖Hop‖ < delta / 2) :
    (N.Mem (ambientSinTwoAngle P Q) → N.Mem Hop →
      delta * N.gaugeReal (ambientSinTwoAngle P Q) ≤
          2 * N.gaugeReal Hop) ∧
      maximalAngle P Q < Real.pi / 4 := by
  sorry

/-- DK-8.2-thm. -/
theorem theorem8_2_residual_commonDomain_whereDefinedUIN_complex
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    {A T : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hT : IsSelfAdjoint T)
    (hdom : T.domain = A.domain)
    {P Q : Submodule ℂ H} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    {alpha beta delta : ℝ} (hdelta : 0 < delta) (hab : beta ≤ alpha)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hQred : _root_.LinearPMap.IsReducing T Q)
    (hQspec : _root_.LinearPMap.realSpectrum
      (T.restrict (_root_.LinearPMap.isInvariant_iff.mp hQred.isInvariant)) ⊆ Set.Icc beta alpha)
    (hQperp : _root_.LinearPMap.realSpectrum
      (T.restrict
        (_root_.LinearPMap.isInvariant_iff.mp hQred.orthogonal.isInvariant))
        ⊆ exterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : CrossedDefectsEquivalent P Q)
    (R : P →L[ℂ] H)
    (hres : ∀ p : P, ∀ hp : (p : H) ∈ T.domain,
      T ⟨(p : H), hp⟩ = A ⟨(p : H), hdom ▸ hp⟩ + R p)
    (hsmall : ‖R‖ < delta / 2) :
    (N.Mem (directedSinTwoAngle P Q) → N.Mem R →
      delta * N.gaugeReal (directedSinTwoAngle P Q) ≤
        2 * N.gaugeReal R) ∧
      maximalAngle P Q < Real.pi / 4 := by
  sorry

/-- DK-8.2-thm. -/
theorem theorem8_2_perturbation_whereDefinedUIN_unbounded_real
    {Er : Type v} [NormedAddCommGroup Er] [InnerProductSpace ℝ Er] [CompleteSpace Er]
    [TopologicalSpace.SeparableSpace Er]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A : Er →ₗ.[ℝ] Er} (hA : IsSelfAdjoint A)
    (Hop : Er →L[ℝ] Er) (hHop : Hop.IsSymmetric)
    {P Q : Submodule ℝ Er} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    {alpha beta delta : ℝ} (hdelta : 0 < delta) (hab : beta ≤ alpha)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hQred : _root_.LinearPMap.IsReducing
      (Hop.toLinearMap +ᵥ A) Q)
    (hQspec : _root_.LinearPMap.realSpectrum
      ((Hop.toLinearMap +ᵥ A).restrict
        (_root_.LinearPMap.isInvariant_iff.mp hQred.isInvariant))
      ⊆ Set.Icc beta alpha)
    (hQperp : _root_.LinearPMap.realSpectrum
      ((Hop.toLinearMap +ᵥ A).restrict
        (_root_.LinearPMap.isInvariant_iff.mp hQred.orthogonal.isInvariant))
        ⊆ exterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : CrossedDefectsEquivalent P Q)
    (hsmall : ‖Hop‖ < delta / 2) :
    (N.Mem (ambientSinTwoAngle P Q) → N.Mem Hop →
      delta * N.gaugeReal (ambientSinTwoAngle P Q) ≤
          2 * N.gaugeReal Hop) ∧
      maximalAngle P Q < Real.pi / 4 := by
  sorry

/-- DK-8.2-thm. -/
theorem theorem8_2_residual_commonDomain_whereDefinedUIN_real
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    {A T : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hT : IsSelfAdjoint T)
    (hdom : T.domain = A.domain)
    {P Q : Submodule ℝ H} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    {alpha beta delta : ℝ} (hdelta : 0 < delta) (hab : beta ≤ alpha)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hQred : _root_.LinearPMap.IsReducing T Q)
    (hQspec : _root_.LinearPMap.realSpectrum
      (T.restrict (_root_.LinearPMap.isInvariant_iff.mp hQred.isInvariant)) ⊆ Set.Icc beta alpha)
    (hQperp : _root_.LinearPMap.realSpectrum
      (T.restrict
        (_root_.LinearPMap.isInvariant_iff.mp hQred.orthogonal.isInvariant))
        ⊆ exterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : CrossedDefectsEquivalent P Q)
    (R : P →L[ℝ] H)
    (hres : ∀ p : P, ∀ hp : (p : H) ∈ T.domain,
      T ⟨(p : H), hp⟩ = A ⟨(p : H), hdom ▸ hp⟩ + R p)
    (hsmall : ‖R‖ < delta / 2) :
    (N.Mem (directedSinTwoAngle P Q) → N.Mem R →
      delta * N.gaugeReal (directedSinTwoAngle P Q) ≤
        2 * N.gaugeReal R) ∧
      maximalAngle P Q < Real.pi / 4 := by
  sorry

/-- DK-8.2-thm. -/
theorem theorem8_2_residual_commonDomain_fullAngle_lt_complex
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A T : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hT : IsSelfAdjoint T)
    (hdom : T.domain = A.domain)
    {P Q : Submodule ℂ H} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    {alpha beta delta : ℝ} (hdelta : 0 < delta) (hab : beta ≤ alpha)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hQred : _root_.LinearPMap.IsReducing T Q)
    (hQspec : _root_.LinearPMap.realSpectrum
      (T.restrict (_root_.LinearPMap.isInvariant_iff.mp hQred.isInvariant)) ⊆ Set.Icc beta alpha)
    (hQperp : _root_.LinearPMap.realSpectrum
      (T.restrict
        (_root_.LinearPMap.isInvariant_iff.mp hQred.orthogonal.isInvariant))
        ⊆ exterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : CrossedDefectsEquivalent P Q)
    (R : P →L[ℂ] H)
    (hres : ∀ p : P, ∀ hp : (p : H) ∈ T.domain,
      T ⟨(p : H), hp⟩ = A ⟨(p : H), hdom ▸ hp⟩ + R p)
    (hsmall : ‖R‖ < delta / 2) :
    maximalAngle P Q < Real.pi / 4 := by
  sorry

/-- DK-8.2-thm. -/
theorem theorem8_2_residual_commonDomain_fullAngle_lt_real
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A T : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hT : IsSelfAdjoint T)
    (hdom : T.domain = A.domain)
    {P Q : Submodule ℝ H} [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    {alpha beta delta : ℝ} (hdelta : 0 < delta) (hab : beta ≤ alpha)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hQred : _root_.LinearPMap.IsReducing T Q)
    (hQspec : _root_.LinearPMap.realSpectrum
      (T.restrict (_root_.LinearPMap.isInvariant_iff.mp hQred.isInvariant)) ⊆ Set.Icc beta alpha)
    (hQperp : _root_.LinearPMap.realSpectrum
      (T.restrict
        (_root_.LinearPMap.isInvariant_iff.mp hQred.orthogonal.isInvariant))
        ⊆ exterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : CrossedDefectsEquivalent P Q)
    (R : P →L[ℝ] H)
    (hres : ∀ p : P, ∀ hp : (p : H) ∈ T.domain,
      T ⟨(p : H), hp⟩ = A ⟨(p : H), hdom ▸ hp⟩ + R p)
    (hsmall : ‖R‖ < delta / 2) :
    maximalAngle P Q < Real.pi / 4 := by
  sorry

end DavisKahanStandalone
