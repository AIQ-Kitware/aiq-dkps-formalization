module

public import Challenge.DavisKahanSource.BranchSelection.FiniteVocabulary
public import DavisKahan.Sources.DavisKahan1970.Section8.Theorem81BlockEigenvalue

/-! # Davis–Kahan 1970, eigenvalue and symmetric gauge bounds on the finite blocks -/

public section

noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace
open Module (finrank)

universe u

open TauCeti.DavisKahan
open TauCeti.DavisKahan.Sylvester
open TauCeti.DavisKahan.Foundation.RealComplexification
open TauCeti.DavisKahan1970.Section8

private theorem separatedLowBranch_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A K : E →L[ℝ] E) (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    {alpha delta : ℝ} (hdelta : 0 < delta) (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P) (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    IsSeparatedLowBranch (A + K)
      (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp) alpha delta := by
  let Q := canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  have hred := (theorem8_1_canonicalBranch_complexified A K P
    hdelta hA hK hAP hPlow hPhigh hKP hKPperp).branch_reduces
  have hQc := complexifySubmodule_canonicalLowBranchReal A K P
    hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨(complexify_reduces_iff (A + K) Q).1 ?_, ?_, ?_⟩
  · rw [TauCeti.RealComplexification.complexify_add, hQc]
    exact hred
  · simpa only [RCLike.re_to_real] using
      canonicalLowBranchReal_form_low A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  · simpa only [RCLike.re_to_real] using
      canonicalLowBranchReal_form_high A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp

section Complex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable (A K : H →L[ℂ] H) (P : Submodule ℂ H)

/-- DK-8.1-thm. -/
theorem theorem8_1_upperEigenvalueRepulsion_blockSourceExact
    [FiniteDimensional ℂ H]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    ∃ Q : Submodule ℂ H,
      IsSeparatedLowBranch (A + K) Q alpha delta ∧
        finrank ℂ (Pᗮ : Submodule ℂ H) = finrank ℂ (Qᗮ : Submodule ℂ H) ∧
        ∀ i : Fin (finrank ℂ (Pᗮ : Submodule ℂ H)),
          ((upperShift A P alpha).singularValue i : ℝ) ≤
            Submodule.principalCosines Pᗮ Qᗮ 0 ^ 2 *
              ((upperShift (A + K) Q alpha).singularValue i : ℝ) := by
  let Q := TauCeti.DavisKahan1970.Section8.branch A K alpha hA hK
  have hQ := TauCeti.DavisKahan1970.Section8.theorem8_1_canonicalBranch A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨Q, ⟨hQ.branch_reduces, hQ.branch_form_low, hQ.branch_form_high⟩,
    TauCeti.DavisKahan1970.Section8.theorem8_1_finrank_orthogonal_branch_eq A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp, ?_⟩
  intro i
  exact TauCeti.DavisKahan1970.Section8.theorem8_1_upperApproximationRepulsion_angle A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp i

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerEigenvalueRepulsion_blockSourceExact
    [FiniteDimensional ℂ H]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    ∃ Q : Submodule ℂ H,
      IsSeparatedLowBranch (A + K) Q alpha delta ∧
        finrank ℂ (P : Submodule ℂ H) = finrank ℂ (Q : Submodule ℂ H) ∧
        ∀ i : Fin (finrank ℂ (P : Submodule ℂ H)),
          ((lowerShift A P alpha delta).singularValue i : ℝ) ≤
            Submodule.principalCosines P Q 0 ^ 2 *
              ((lowerShift (A + K) Q alpha delta).singularValue i : ℝ) := by
  let Q := TauCeti.DavisKahan1970.Section8.branch A K alpha hA hK
  have hQ := TauCeti.DavisKahan1970.Section8.theorem8_1_canonicalBranch A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨Q, ⟨hQ.branch_reduces, hQ.branch_form_low, hQ.branch_form_high⟩,
    TauCeti.DavisKahan1970.Section8.theorem8_1_finrank_branch_eq A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp, ?_⟩
  intro i
  exact TauCeti.DavisKahan1970.Section8.theorem8_1_lowerApproximationRepulsion_angle A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp i

/-- DK-8.1-thm. -/
theorem theorem8_1_upperSymmetricGaugeEigenvalue_blockSourceExact
    [FiniteDimensional ℂ H]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    ∃ Q : Submodule ℂ H,
      IsSeparatedLowBranch (A + K) Q alpha delta ∧
        finrank ℂ (Pᗮ : Submodule ℂ H) = finrank ℂ (Qᗮ : Submodule ℂ H) ∧
        ∀ Phi : Seminorm ℝ (Fin (finrank ℂ (Pᗮ : Submodule ℂ H)) → ℝ),
          Phi.IsSymmetricGauge →
            Phi (fun i => ((upperShift A P alpha).singularValue i : ℝ)) ≤
              Phi (fun i => ((upperShift (A + K) Q alpha).singularValue i : ℝ) *
                Submodule.principalCosines Pᗮ Qᗮ i ^ 2) := by
  let Q := TauCeti.DavisKahan1970.Section8.branch A K alpha hA hK
  have hQ := TauCeti.DavisKahan1970.Section8.theorem8_1_canonicalBranch A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨Q, ⟨hQ.branch_reduces, hQ.branch_form_low, hQ.branch_form_high⟩,
    TauCeti.DavisKahan1970.Section8.theorem8_1_finrank_orthogonal_branch_eq A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp, ?_⟩
  intro Phi hPhi
  have hmaj := TauCeti.DavisKahan1970.Section8.theorem8_1_upperWeightedWeakMajorization A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  have hle : finrank ℂ (Pᗮ : Submodule ℂ H) ≤ finrank ℂ H := Submodule.finrank_le _
  have h := (TauCeti.DavisKahan1970.Section8.weaklyMajorized_comp_castLE hle hmaj).apply_le hPhi
  dsimp only [Q]
  simpa only [Fin.val_castLE, approximationNumber_cosineBlock_eq_principalCosines,
    upperBlockShift, upperShift] using h

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerSymmetricGaugeEigenvalue_blockSourceExact
    [FiniteDimensional ℂ H]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    ∃ Q : Submodule ℂ H,
      IsSeparatedLowBranch (A + K) Q alpha delta ∧
        finrank ℂ (P : Submodule ℂ H) = finrank ℂ (Q : Submodule ℂ H) ∧
        ∀ Phi : Seminorm ℝ (Fin (finrank ℂ (P : Submodule ℂ H)) → ℝ),
          Phi.IsSymmetricGauge →
            Phi (fun i => ((lowerShift A P alpha delta).singularValue i : ℝ)) ≤
              Phi (fun i => ((lowerShift (A + K) Q alpha delta).singularValue i : ℝ) *
                Submodule.principalCosines P Q i ^ 2) := by
  let Q := TauCeti.DavisKahan1970.Section8.branch A K alpha hA hK
  have hQ := TauCeti.DavisKahan1970.Section8.theorem8_1_canonicalBranch A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨Q, ⟨hQ.branch_reduces, hQ.branch_form_low, hQ.branch_form_high⟩,
    TauCeti.DavisKahan1970.Section8.theorem8_1_finrank_branch_eq A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp, ?_⟩
  intro Phi hPhi
  have hmaj := TauCeti.DavisKahan1970.Section8.theorem8_1_lowerWeightedWeakMajorization A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  have hle : finrank ℂ (P : Submodule ℂ H) ≤ finrank ℂ H := Submodule.finrank_le _
  have h := (TauCeti.DavisKahan1970.Section8.weaklyMajorized_comp_castLE hle hmaj).apply_le hPhi
  dsimp only [Q]
  simpa only [Fin.val_castLE, approximationNumber_lowerCosineBlock_eq_principalCosines,
    lowerBlockShift, lowerShift] using h

end Complex

section Real

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable (A K : E →L[ℝ] E) (P : Submodule ℝ E)

/-- DK-8.1-thm. -/
theorem theorem8_1_upperEigenvalueRepulsion_blockSourceExact_real
    [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    ∃ Q : Submodule ℝ E,
      IsSeparatedLowBranch (A + K) Q alpha delta ∧
        finrank ℝ (Pᗮ : Submodule ℝ E) = finrank ℝ (Qᗮ : Submodule ℝ E) ∧
        ∀ i : Fin (finrank ℝ (Pᗮ : Submodule ℝ E)),
          ((upperShift A P alpha).singularValue i : ℝ) ≤
            Submodule.principalCosines Pᗮ Qᗮ 0 ^ 2 *
              ((upperShift (A + K) Q alpha).singularValue i : ℝ) := by
  let Q := TauCeti.DavisKahan1970.Section8.canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨Q, separatedLowBranch_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp,
    TauCeti.DavisKahan1970.Section8.theorem8_1_finrank_orthogonal_branch_eq_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp, ?_⟩
  intro i
  exact TauCeti.DavisKahan1970.Section8.theorem8_1_upperApproximationRepulsion_angle_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp i

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerEigenvalueRepulsion_blockSourceExact_real
    [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    ∃ Q : Submodule ℝ E,
      IsSeparatedLowBranch (A + K) Q alpha delta ∧
        finrank ℝ (P : Submodule ℝ E) = finrank ℝ (Q : Submodule ℝ E) ∧
        ∀ i : Fin (finrank ℝ (P : Submodule ℝ E)),
          ((lowerShift A P alpha delta).singularValue i : ℝ) ≤
            Submodule.principalCosines P Q 0 ^ 2 *
              ((lowerShift (A + K) Q alpha delta).singularValue i : ℝ) := by
  let Q := TauCeti.DavisKahan1970.Section8.canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨Q, separatedLowBranch_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp,
    TauCeti.DavisKahan1970.Section8.theorem8_1_finrank_branch_eq_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp, ?_⟩
  intro i
  exact TauCeti.DavisKahan1970.Section8.theorem8_1_lowerApproximationRepulsion_angle_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp i

/-- DK-8.1-thm. -/
theorem theorem8_1_upperSymmetricGaugeEigenvalue_blockSourceExact_real

    [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    ∃ Q : Submodule ℝ E,
      IsSeparatedLowBranch (A + K) Q alpha delta ∧
        finrank ℝ (Pᗮ : Submodule ℝ E) = finrank ℝ (Qᗮ : Submodule ℝ E) ∧
        ∀ Phi : Seminorm ℝ (Fin (finrank ℝ (Pᗮ : Submodule ℝ E)) → ℝ),
          Phi.IsSymmetricGauge →
            Phi (fun i => ((upperShift A P alpha).singularValue i : ℝ)) ≤
              Phi (fun i => ((upperShift (A + K) Q alpha).singularValue i : ℝ) *
                Submodule.principalCosines Pᗮ Qᗮ i ^ 2) := by
  let Q := TauCeti.DavisKahan1970.Section8.canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨Q, separatedLowBranch_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp,
    TauCeti.DavisKahan1970.Section8.theorem8_1_finrank_orthogonal_branch_eq_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp, ?_⟩
  intro Phi hPhi
  have hmaj := TauCeti.DavisKahan1970.Section8.theorem8_1_upperWeightedWeakMajorization_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  have hle : finrank ℝ (Pᗮ : Submodule ℝ E) ≤ finrank ℝ E := Submodule.finrank_le _
  have h := (TauCeti.DavisKahan1970.Section8.weaklyMajorized_comp_castLE hle hmaj).apply_le hPhi
  dsimp only [Q]
  simpa only [Fin.val_castLE, approximationNumber_cosineBlock_eq_principalCosines,
    upperBlockShift, upperShift] using h

/-- DK-8.1-thm. -/
theorem theorem8_1_lowerSymmetricGaugeEigenvalue_blockSourceExact_real

    [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    ∃ Q : Submodule ℝ E,
      IsSeparatedLowBranch (A + K) Q alpha delta ∧
        finrank ℝ (P : Submodule ℝ E) = finrank ℝ (Q : Submodule ℝ E) ∧
        ∀ Phi : Seminorm ℝ (Fin (finrank ℝ (P : Submodule ℝ E)) → ℝ),
          Phi.IsSymmetricGauge →
            Phi (fun i => ((lowerShift A P alpha delta).singularValue i : ℝ)) ≤
              Phi (fun i => ((lowerShift (A + K) Q alpha delta).singularValue i : ℝ) *
                Submodule.principalCosines P Q i ^ 2) := by
  let Q := TauCeti.DavisKahan1970.Section8.canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  refine ⟨Q, separatedLowBranch_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp,
    TauCeti.DavisKahan1970.Section8.theorem8_1_finrank_branch_eq_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp, ?_⟩
  intro Phi hPhi
  have hmaj := TauCeti.DavisKahan1970.Section8.theorem8_1_lowerWeightedWeakMajorization_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp
  have hle : finrank ℝ (P : Submodule ℝ E) ≤ finrank ℝ E := Submodule.finrank_le _
  have h := (TauCeti.DavisKahan1970.Section8.weaklyMajorized_comp_castLE hle hmaj).apply_le hPhi
  dsimp only [Q]
  simpa only [Fin.val_castLE, approximationNumber_lowerCosineBlock_eq_principalCosines,
    lowerBlockShift, lowerShift] using h

end Real

end DavisKahanStandalone
