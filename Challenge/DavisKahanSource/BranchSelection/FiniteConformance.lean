module

public import Challenge.DavisKahanSource.BranchSelection.FiniteVocabulary

/-! # Davis–Kahan 1970, eigenvalue and symmetric gauge bounds on the finite blocks -/

public section

set_option warn.sorry false

namespace DavisKahanStandalone

open scoped InnerProductSpace
open Module (finrank)

universe u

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Real

end DavisKahanStandalone
