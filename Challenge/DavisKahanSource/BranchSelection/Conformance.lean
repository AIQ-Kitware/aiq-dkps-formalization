module

public import DavisKahan.Sources.DavisKahan1970.Ideals.WhereDefinedNormTransfer
public import DavisKahan.Sources.DavisKahan1970.Section8.Theorem81BlockVocabulary
public import DavisKahan.Sources.DavisKahan1970.Section8.Theorem81UnboundedReal
public import DavisKahan.Sources.DavisKahan1970.Section8.Theorem82SourceUnbounded
public import ForTauCeti.Analysis.InnerProductSpace.Projection.ComplexRealBlocks

/-! Independent statements for the Davis–Kahan 1970 source results. -/

public section

set_option warn.sorry false

section

open _root_.LinearPMap (isSelfAdjoint_perturb_bounded)

open _root_.ContinuousLinearMap (isSelfAdjoint_iff_isSymmetric)

open scoped InnerProductSpace

namespace TauCeti

namespace DavisKahan1970

namespace Section8

open DavisKahan

open TauCeti.DavisKahan.ExactSinTheta

noncomputable section

universe v

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

section Complex

variable {Hc : Type v} [NormedAddCommGroup Hc] [InnerProductSpace ℂ Hc]
  [CompleteSpace Hc]

variable {A : Hc →ₗ.[ℂ] Hc} {Hop : Hc →L[ℂ] Hc} {P : Submodule ℂ Hc}
  [P.HasOrthogonalProjection] {alpha delta : ℝ}

/-- DK-8.1-thm. -/
theorem theorem8_1_maximalAngle_le_iff_blockPlacement_unbounded_complex
    [TopologicalSpace.SeparableSpace Hc]
    (hA : IsSelfAdjoint A) (hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hPlow : TauCeti.LinearPMap.SemiboundedAbove
      (TauCeti.LinearPMap.reducingRestriction A P hPred) alpha)
    (hPhigh : TauCeti.LinearPMap.SemiboundedBelow
      (TauCeti.LinearPMap.reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (hdelta : 0 < delta)
    (Q : Submodule ℂ Hc) [Q.HasOrthogonalProjection]
    (hQred : _root_.LinearPMap.IsReducing (Hop.toLinearMap +ᵥ A) Q)
    (_hcross : DavisKahan.CrossedDefectsEquivalent P Q) :
    TauCeti.DavisKahanExt.maximalAngle P Q ≤ Real.pi / 4 ↔
      (TauCeti.LinearPMap.SemiboundedAbove
          (TauCeti.LinearPMap.reducingRestriction
            (Hop.toLinearMap +ᵥ A) Q hQred) alpha ∧
        TauCeti.LinearPMap.SemiboundedBelow
          (TauCeti.LinearPMap.reducingRestriction
            (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal)
          (alpha + delta)) := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerCompressionRepulsion_sourceExact_unbounded_complex
    [TopologicalSpace.SeparableSpace Hc]
    (_hA : IsSelfAdjoint A) (_hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (_hPlow : TauCeti.LinearPMap.SemiboundedAbove
      (TauCeti.LinearPMap.reducingRestriction A P hPred) alpha)
    (_hPhigh : TauCeti.LinearPMap.SemiboundedBelow
      (TauCeti.LinearPMap.reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (_hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (_hdelta : 0 < delta)
    (Q : Submodule ℂ Hc) [Q.HasOrthogonalProjection]
    (hQred : _root_.LinearPMap.IsReducing (Hop.toLinearMap +ᵥ A) Q)
    (_hQlow : TauCeti.LinearPMap.SemiboundedAbove
      (TauCeti.LinearPMap.reducingRestriction
        (Hop.toLinearMap +ᵥ A) Q hQred) alpha)
    (hQhigh : TauCeti.LinearPMap.SemiboundedBelow
      (TauCeti.LinearPMap.reducingRestriction
        (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal) (alpha + delta))
    (_hQangle : sourceFullAngleLeC P Q (Real.pi / 4))
    (_hcross : DavisKahan.CrossedDefectsEquivalent P Q)
    (x : (Hop.toLinearMap +ᵥ A).domain) (hx : (x : Hc) ∈ P) :
    (alpha + delta) * ‖(x : Hc)‖ ^ 2 - RCLike.re ⟪A ⟨(x : Hc), x.2⟩, (x : Hc)⟫_ℂ ≤
      (alpha + delta) * ‖Q.starProjection (x : Hc)‖ ^ 2
        - RCLike.re ⟪(Hop.toLinearMap +ᵥ A)
            ⟨Q.starProjection (x : Hc), hQred.starProjection_mem_domain x.property⟩,
          Q.starProjection (x : Hc)⟫_ℂ := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_exists_branch_withCompression_unbounded_complex
    [TopologicalSpace.SeparableSpace Hc]
    (hA : IsSelfAdjoint A) (hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hPlow : TauCeti.LinearPMap.SemiboundedAbove
      (TauCeti.LinearPMap.reducingRestriction A P hPred) alpha)
    (hPhigh : TauCeti.LinearPMap.SemiboundedBelow
      (TauCeti.LinearPMap.reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (hdelta : 0 < delta) :
    ∃ (Q : Submodule ℂ Hc) (hQinst : Q.HasOrthogonalProjection),
      haveI := hQinst
      ∃ hQred : _root_.LinearPMap.IsReducing
          (Hop.toLinearMap +ᵥ A) Q,
        (TauCeti.LinearPMap.SemiboundedAbove
            (TauCeti.LinearPMap.reducingRestriction
              (Hop.toLinearMap +ᵥ A) Q hQred) alpha ∧
          TauCeti.LinearPMap.SemiboundedBelow
            (TauCeti.LinearPMap.reducingRestriction
              (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal)
            (alpha + delta) ∧
          sourceFullAngleLeC P Q (Real.pi / 4)) ∧
        (∀ x : (Hop.toLinearMap +ᵥ A).domain, (x : Hc) ∈ Pᗮ →
          RCLike.re ⟪A ⟨(x : Hc), x.2⟩, (x : Hc)⟫_ℂ - alpha * ‖(x : Hc)‖ ^ 2 ≤
            RCLike.re ⟪(Hop.toLinearMap +ᵥ A)
                ⟨Qᗮ.starProjection (x : Hc), TauCeti.LinearPMap.IsReducing.orthogonalStarProjection_mem_domain hQred x.property⟩,
              Qᗮ.starProjection (x : Hc)⟫_ℂ
              - alpha * ‖Qᗮ.starProjection (x : Hc)‖ ^ 2) ∧
        (∀ x : (Hop.toLinearMap +ᵥ A).domain, (x : Hc) ∈ P →
          (alpha + delta) * ‖(x : Hc)‖ ^ 2 - RCLike.re ⟪A ⟨(x : Hc), x.2⟩, (x : Hc)⟫_ℂ ≤
            (alpha + delta) * ‖Q.starProjection (x : Hc)‖ ^ 2
              - RCLike.re ⟪(Hop.toLinearMap +ᵥ A)
                  ⟨Q.starProjection (x : Hc), hQred.starProjection_mem_domain x.property⟩,
                Q.starProjection (x : Hc)⟫_ℂ) := by
  sorry

end Complex

section Real

variable {Er : Type v} [NormedAddCommGroup Er] [InnerProductSpace ℝ Er]
  [CompleteSpace Er]

variable {A : Er →ₗ.[ℝ] Er} {Hop : Er →L[ℝ] Er} {P : Submodule ℝ Er}
  [P.HasOrthogonalProjection] {alpha delta : ℝ}

/-- DK-8.1-thm. -/
theorem theorem8_1_maximalAngle_le_iff_blockPlacement_unbounded_real
    [TopologicalSpace.SeparableSpace Er]
    (hA : IsSelfAdjoint A) (hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hPlow : TauCeti.LinearPMap.SemiboundedAbove
      (TauCeti.LinearPMap.reducingRestriction A P hPred) alpha)
    (hPhigh : TauCeti.LinearPMap.SemiboundedBelow
      (TauCeti.LinearPMap.reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (hdelta : 0 < delta)
    (Q : Submodule ℝ Er) [Q.HasOrthogonalProjection]
    (hQred : _root_.LinearPMap.IsReducing (Hop.toLinearMap +ᵥ A) Q)
    (_hcross : DavisKahan.CrossedDefectsEquivalent P Q) :
    TauCeti.DavisKahanExt.maximalAngle P Q ≤ Real.pi / 4 ↔
      (TauCeti.LinearPMap.SemiboundedAbove
          (TauCeti.LinearPMap.reducingRestriction
            (Hop.toLinearMap +ᵥ A) Q hQred) alpha ∧
        TauCeti.LinearPMap.SemiboundedBelow
          (TauCeti.LinearPMap.reducingRestriction
            (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal)
          (alpha + delta)) := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerCompressionRepulsion_sourceExact_unbounded_real
    [TopologicalSpace.SeparableSpace Er]
    (_hA : IsSelfAdjoint A) (_hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (_hPlow : TauCeti.LinearPMap.SemiboundedAbove
      (TauCeti.LinearPMap.reducingRestriction A P hPred) alpha)
    (_hPhigh : TauCeti.LinearPMap.SemiboundedBelow
      (TauCeti.LinearPMap.reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (_hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (_hdelta : 0 < delta)
    (Q : Submodule ℝ Er) [Q.HasOrthogonalProjection]
    (hQred : _root_.LinearPMap.IsReducing (Hop.toLinearMap +ᵥ A) Q)
    (_hQlow : TauCeti.LinearPMap.SemiboundedAbove
      (TauCeti.LinearPMap.reducingRestriction
        (Hop.toLinearMap +ᵥ A) Q hQred) alpha)
    (hQhigh : TauCeti.LinearPMap.SemiboundedBelow
      (TauCeti.LinearPMap.reducingRestriction
        (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal) (alpha + delta))
    (_hQangle : sourceFullAngleLeR P Q (Real.pi / 4))
    (_hcross : DavisKahan.CrossedDefectsEquivalent P Q)
    (x : (Hop.toLinearMap +ᵥ A).domain) (hx : (x : Er) ∈ P) :
    (alpha + delta) * ‖(x : Er)‖ ^ 2 - ⟪A ⟨(x : Er), x.2⟩, (x : Er)⟫_ℝ ≤
      (alpha + delta) * ‖Q.starProjection (x : Er)‖ ^ 2
        - ⟪(Hop.toLinearMap +ᵥ A)
            ⟨Q.starProjection (x : Er), hQred.starProjection_mem_domain x.property⟩,
          Q.starProjection (x : Er)⟫_ℝ := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_exists_branch_withCompression_unbounded_real
    [TopologicalSpace.SeparableSpace Er]
    (hA : IsSelfAdjoint A) (hH : Hop.IsSymmetric)
    (hPred : _root_.LinearPMap.IsReducing A P)
    (hPlow : TauCeti.LinearPMap.SemiboundedAbove
      (TauCeti.LinearPMap.reducingRestriction A P hPred) alpha)
    (hPhigh : TauCeti.LinearPMap.SemiboundedBelow
      (TauCeti.LinearPMap.reducingRestriction A Pᗮ hPred.orthogonal) (alpha + delta))
    (hHP : ∀ x ∈ P, Hop x ∈ Pᗮ) (hHPperp : ∀ x ∈ Pᗮ, Hop x ∈ P)
    (hdelta : 0 < delta) :
    ∃ (Q : Submodule ℝ Er) (hQinst : Q.HasOrthogonalProjection),
      haveI := hQinst
      ∃ hQred : _root_.LinearPMap.IsReducing
          (Hop.toLinearMap +ᵥ A) Q,
        (TauCeti.LinearPMap.SemiboundedAbove
            (TauCeti.LinearPMap.reducingRestriction
              (Hop.toLinearMap +ᵥ A) Q hQred) alpha ∧
          TauCeti.LinearPMap.SemiboundedBelow
            (TauCeti.LinearPMap.reducingRestriction
              (Hop.toLinearMap +ᵥ A) Qᗮ hQred.orthogonal)
            (alpha + delta) ∧
          sourceFullAngleLeR P Q (Real.pi / 4)) ∧
        (∀ x : (Hop.toLinearMap +ᵥ A).domain, (x : Er) ∈ Pᗮ →
          ⟪A ⟨(x : Er), x.2⟩, (x : Er)⟫_ℝ - alpha * ‖(x : Er)‖ ^ 2 ≤
            ⟪(Hop.toLinearMap +ᵥ A)
                ⟨Qᗮ.starProjection (x : Er), TauCeti.LinearPMap.IsReducing.orthogonalStarProjection_mem_domain hQred x.property⟩,
              Qᗮ.starProjection (x : Er)⟫_ℝ
              - alpha * ‖Qᗮ.starProjection (x : Er)‖ ^ 2) ∧
        (∀ x : (Hop.toLinearMap +ᵥ A).domain, (x : Er) ∈ P →
          (alpha + delta) * ‖(x : Er)‖ ^ 2 - ⟪A ⟨(x : Er), x.2⟩, (x : Er)⟫_ℝ ≤
            (alpha + delta) * ‖Q.starProjection (x : Er)‖ ^ 2
              - ⟪(Hop.toLinearMap +ᵥ A)
                  ⟨Q.starProjection (x : Er), hQred.starProjection_mem_domain x.property⟩,
                Q.starProjection (x : Er)⟫_ℝ) := by
  sorry

end Real

end

end Section8

end DavisKahan1970

end TauCeti

end

section

open TauCeti.DavisKahan.Angle

namespace TauCeti

namespace DavisKahan1970

namespace Section8

open scoped InnerProductSpace

open TauCeti.DavisKahan

open TauCeti.DavisKahan.Sylvester

open Module (finrank)

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

noncomputable section

universe u

section Complex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (A K : H →L[ℂ] H) (P : Submodule ℂ H)

/-- DK-8.1-thm. -/
theorem theorem8_1_upperEigenvalueRepulsion_blockSourceExact [FiniteDimensional ℂ H]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (i : Fin (finrank ℂ (Pᗮ : Submodule ℂ H))) :
    (isSymmetric_upperBlockCompression hA P alpha).eigenvalues rfl i ≤
      Submodule.principalCosines Pᗮ (branch A K alpha hA hK)ᗮ 0 ^ 2 *
        (isSymmetric_upperBlockCompression (hA.add hK)
            (branch A K alpha hA hK) alpha).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq A K P hdelta hA hK hAP
            hPlow hPhigh hKP hKPperp) i) := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerEigenvalueRepulsion_blockSourceExact [FiniteDimensional ℂ H]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (i : Fin (finrank ℂ (P : Submodule ℂ H))) :
    (isSymmetric_lowerBlockCompression hA P alpha delta).eigenvalues rfl i ≤
      Submodule.principalCosines P (branch A K alpha hA hK) 0 ^ 2 *
        (isSymmetric_lowerBlockCompression (hA.add hK)
            (branch A K alpha hA hK) alpha delta).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_branch_eq A K P hdelta hA hK hAP
            hPlow hPhigh hKP hKPperp) i) := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_upperSymmetricGaugeEigenvalue_blockSourceExact [FiniteDimensional ℂ H]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (Phi : Seminorm ℝ (Fin (finrank ℂ (Pᗮ : Submodule ℂ H)) → ℝ))
    (hPhi : Phi.IsSymmetricGauge) :
    Phi (fun i => (isSymmetric_upperBlockCompression hA P alpha).eigenvalues rfl i)
      ≤ Phi (fun i =>
        (isSymmetric_upperBlockCompression (hA.add hK)
            (branch A K alpha hA hK) alpha).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq A K P hdelta hA hK hAP
            hPlow hPhigh hKP hKPperp) i) *
          Submodule.principalCosines Pᗮ (branch A K alpha hA hK)ᗮ (i : ℕ) ^ 2) := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerSymmetricGaugeEigenvalue_blockSourceExact [FiniteDimensional ℂ H]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (Phi : Seminorm ℝ (Fin (finrank ℂ (P : Submodule ℂ H)) → ℝ))
    (hPhi : Phi.IsSymmetricGauge) :
    Phi (fun i => (isSymmetric_lowerBlockCompression hA P alpha delta).eigenvalues rfl i)
      ≤ Phi (fun i =>
        (isSymmetric_lowerBlockCompression (hA.add hK)
            (branch A K alpha hA hK) alpha delta).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_branch_eq A K P hdelta hA hK hAP
            hPlow hPhigh hKP hKPperp) i) *
          Submodule.principalCosines P (branch A K alpha hA hK) (i : ℕ) ^ 2) := by
  sorry

end Complex

section Real

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (A K : E →L[ℝ] E) (P : Submodule ℝ E)

/-- DK-8.1-thm. -/
theorem theorem8_1_upperEigenvalueRepulsion_blockSourceExact_real [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (i : Fin (finrank ℝ (Pᗮ : Submodule ℝ E))) :
    (isSymmetric_upperBlockCompression hA P alpha).eigenvalues rfl i ≤
      Submodule.principalCosines Pᗮ (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
            hPhigh hKP hKPperp)ᗮ 0 ^ 2 *
        (isSymmetric_upperBlockCompression (hA.add hK) (canonicalLowBranchReal A K P hdelta hA hK
            hAP hPlow
              hPhigh hKP hKPperp) alpha).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq_real A K P hdelta hA hK hAP
              hPlow hPhigh hKP hKPperp) i) := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerEigenvalueRepulsion_blockSourceExact_real [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (i : Fin (finrank ℝ (P : Submodule ℝ E))) :
    (isSymmetric_lowerBlockCompression hA P alpha delta).eigenvalues rfl i ≤
      Submodule.principalCosines P (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
            hPhigh hKP hKPperp) 0 ^ 2 *
        (isSymmetric_lowerBlockCompression (hA.add hK) (canonicalLowBranchReal A K P hdelta hA hK
            hAP hPlow
              hPhigh hKP hKPperp) alpha delta).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_branch_eq_real A K P hdelta hA hK hAP
              hPlow hPhigh hKP hKPperp) i) := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_upperSymmetricGaugeEigenvalue_blockSourceExact_real
    [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (Phi : Seminorm ℝ (Fin (finrank ℝ (Pᗮ : Submodule ℝ E)) → ℝ))
    (hPhi : Phi.IsSymmetricGauge) :
    Phi (fun i => (isSymmetric_upperBlockCompression hA P alpha).eigenvalues rfl i)
      ≤ Phi (fun i =>
        (isSymmetric_upperBlockCompression (hA.add hK) (canonicalLowBranchReal A K P hdelta hA hK
            hAP hPlow
              hPhigh hKP hKPperp) alpha).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq_real A K P hdelta hA hK hAP
              hPlow hPhigh hKP hKPperp) i) *
          Submodule.principalCosines Pᗮ (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
                hPhigh hKP hKPperp)ᗮ (i : ℕ) ^ 2) := by
  sorry

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerSymmetricGaugeEigenvalue_blockSourceExact_real
    [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (Phi : Seminorm ℝ (Fin (finrank ℝ (P : Submodule ℝ E)) → ℝ))
    (hPhi : Phi.IsSymmetricGauge) :
    Phi (fun i => (isSymmetric_lowerBlockCompression hA P alpha delta).eigenvalues rfl i)
      ≤ Phi (fun i =>
        (isSymmetric_lowerBlockCompression (hA.add hK) (canonicalLowBranchReal A K P hdelta hA hK
            hAP hPlow
              hPhigh hKP hKPperp) alpha delta).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_branch_eq_real A K P hdelta hA hK hAP
              hPlow hPhigh hKP hKPperp) i) *
          Submodule.principalCosines P (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
                hPhigh hKP hKPperp) (i : ℕ) ^ 2) := by
  sorry

end Real

end

end Section8

end DavisKahan1970

end TauCeti

end

section

namespace TauCeti.DavisKahan1970.Section8

open TauCeti TauCeti.DavisKahan TauCeti.DavisKahan.ExactSinTheta

open TauCeti.DavisKahan.Angle TauCeti.DavisKahan.Sylvester

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

noncomputable section

universe u v

section perturbationcomplex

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
        ⊆ bandExterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : DavisKahan.CrossedDefectsEquivalent P Q)
    (hsmall : ‖Hop‖ < delta / 2) :
    (N.Mem (TauCeti.DavisKahan.Angle.sinTwoAngleOperator P Q) → N.Mem Hop →
      delta * N.gaugeReal (TauCeti.DavisKahan.Angle.sinTwoAngleOperator P Q) ≤
          2 * N.gaugeReal Hop) ∧
      sourceFullAngleLtC P Q (Real.pi / 4) := by
  sorry

end perturbationcomplex

section residualcomplex

/-- DK-8.2-thm. -/
theorem theorem8_2_residual_commonDomain_whereDefinedUIN_complex
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N : TauCeti.DavisKahan.ExactSinTheta.NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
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
        ⊆ bandExterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : DavisKahan.CrossedDefectsEquivalent P Q)
    (R : P →L[ℂ] H)
    (hres : ∀ p : P, ∀ hp : (p : H) ∈ T.domain,
      T ⟨(p : H), hp⟩ = A ⟨(p : H), hdom ▸ hp⟩ + R p)
    (hsmall : ‖R‖ < delta / 2) :
    (N.Mem (TauCeti.DavisKahan.Angle.directedSinTwoAngleOperator P Q) → N.Mem R →
      delta * N.gaugeReal (TauCeti.DavisKahan.Angle.directedSinTwoAngleOperator P Q) ≤
        2 * N.gaugeReal R) ∧
      sourceFullAngleLtC P Q (Real.pi / 4) := by
  sorry

end residualcomplex

section perturbationreal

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
        ⊆ bandExterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : DavisKahan.CrossedDefectsEquivalent P Q)
    (hsmall : ‖Hop‖ < delta / 2) :
    (N.Mem (TauCeti.DavisKahan.Angle.sinTwoAngleOperator P Q) → N.Mem Hop →
      delta * N.gaugeReal (TauCeti.DavisKahan.Angle.sinTwoAngleOperator P Q) ≤
          2 * N.gaugeReal Hop) ∧
      sourceFullAngleLtR P Q (Real.pi / 4) := by
  sorry

end perturbationreal

section residualreal

/-- DK-8.2-thm. -/
theorem theorem8_2_residual_commonDomain_whereDefinedUIN_real
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (N : TauCeti.DavisKahan.ExactSinTheta.NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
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
        ⊆ bandExterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : DavisKahan.CrossedDefectsEquivalent P Q)
    (R : P →L[ℝ] H)
    (hres : ∀ p : P, ∀ hp : (p : H) ∈ T.domain,
      T ⟨(p : H), hp⟩ = A ⟨(p : H), hdom ▸ hp⟩ + R p)
    (hsmall : ‖R‖ < delta / 2) :
    (N.Mem (TauCeti.DavisKahan.Angle.directedSinTwoAngleOperator P Q) → N.Mem R →
      delta * N.gaugeReal (TauCeti.DavisKahan.Angle.directedSinTwoAngleOperator P Q) ≤
        2 * N.gaugeReal R) ∧
      sourceFullAngleLtR P Q (Real.pi / 4) := by
  sorry

end residualreal

end

end TauCeti.DavisKahan1970.Section8

end

section

open _root_.LinearPMap (isSelfAdjoint_perturb_bounded)

open _root_.ContinuousLinearMap (isSelfAdjoint_iff_isSymmetric)

open scoped InnerProductSpace

attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

namespace TauCeti.DavisKahan1970.Section8

open TauCeti.DavisKahan TauCeti.DavisKahan.ExactSinTheta

noncomputable section

universe v

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]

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
        ⊆ bandExterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : DavisKahan.CrossedDefectsEquivalent P Q)
    (R : P →L[ℂ] H)
    (hres : ∀ p : P, ∀ hp : (p : H) ∈ T.domain,
      T ⟨(p : H), hp⟩ = A ⟨(p : H), hdom ▸ hp⟩ + R p)
    (hsmall : ‖R‖ < delta / 2) :
    sourceFullAngleLtC P Q (Real.pi / 4) := by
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
        ⊆ bandExterior beta alpha delta)
    (hPspec : _root_.LinearPMap.realSpectrum
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hPred.isInvariant))
      ⊆ Set.Icc (beta - delta / 2) (alpha + delta / 2))
    (hcross : DavisKahan.CrossedDefectsEquivalent P Q)
    (R : P →L[ℝ] H)
    (hres : ∀ p : P, ∀ hp : (p : H) ∈ T.domain,
      T ⟨(p : H), hp⟩ = A ⟨(p : H), hdom ▸ hp⟩ + R p)
    (hsmall : ‖R‖ < delta / 2) :
    sourceFullAngleLtR P Q (Real.pi / 4) := by
  sorry

end

end TauCeti.DavisKahan1970.Section8

end
