/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
public import DavisKahan.Sources.DavisKahan1970.Section8.Theorem81BlockVocabulary
public import DavisKahan.Sources.DavisKahan1970.Section8.Theorem81EigenvalueSource
public import ForTauCeti.Analysis.OperatorIdeal.ApproximationNumber.PrescribedSequence

/-!
# Theorem 8.1 (ii) and (iii) on the blocks themselves

Davis and Kahan index parts (ii) and (iii) by the ordered eigenvalues of the
*blocks*: `α_k` are the eigenvalues of `A₁`, `λ_k` those of `Λ₁`, and part
(iii)'s symmetric gauge acts on `n` numbers where `n` is the block dimension.
`upperBlockShift` and `lowerBlockShift` are those blocks **extended by zero to
the ambient space**, so their eigenvalue lists are the printed ones followed by
zeros and a gauge on them is quantified at `finrank H`.  That is a different
public object.

This module carries the blocks as operators on their own spaces and the three
facts that put the printed statements on them.

* `upperBlockCompression`, `lowerBlockCompression` — `A₁ − α` on `Pᗮ` and
  `(α + δ) − A₀` on `P`, as operators there.
* `approximationNumber_upperBlockCompression` — extending by zero does not move
  an approximation number, so the ambient estimates transfer verbatim.
* `finrank_orthogonal_eq_of_isAcute` — the two blocks live on *different* spaces
  `Pᗮ` and `Qᗮ`, and naming the right-hand list at the left-hand indices needs
  their dimensions to agree.  They do: Theorem 8.1's own conclusion puts the
  projection gap strictly inside the quarter turn, which is acuteness, which is
  injectivity of each projection on the other subspace in both directions.
-/

public section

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

/-! ### Part (ii) on the printed block eigenvalue lists -/

variable (A K : H →L[ℂ] H) (P : Submodule ℂ H)

set_option maxHeartbeats 1000000 in
/-- **Davis--Kahan 1970, Theorem 8.1 (ii), upper block, on the printed block
eigenvalue lists.**

`α_k − α ≤ ‖C₁‖₁² (λ_k − α)`, where `α_k` are the ordered eigenvalues of `A₁`
*on `Pᗮ`* and `λ_k` those of `Λ₁` *on `Qᗮ`* — not of those operators extended by
zero to the ambient space, whose lists are these followed by zeros.  The index
runs over the block dimension, and the two blocks have the same dimension by
`theorem8_1_finrank_orthogonal_branch_eq`, which is Theorem 8.1's own acuteness
conclusion. -/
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
  have heigA := approximationNumber_upperBlockCompression_eq_eigenvalues hA P alpha
    (upperBlockShift_nonneg A P hdelta.le hA hPhigh) i
  have heigQ := approximationNumber_upperBlockCompression_eq_eigenvalues (hA.add hK)
    (branch A K alpha hA hK) alpha
    (theorem8_1_perturbedUpperBlockShift_nonneg A K P hdelta hA hK hAP hPlow
      hPhigh hKP hKPperp)
    (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq A K P hdelta hA hK hAP
      hPlow hPhigh hKP hKPperp) i)
  simp only [Fin.val_cast] at heigQ
  have h := theorem8_1_upperApproximationRepulsion_angle A K P hdelta hA hK hAP
    hPlow hPhigh hKP hKPperp (i : ℕ)
  rw [← approximationNumber_upperBlockCompression A P alpha,
    ← approximationNumber_upperBlockCompression (A + K) (branch A K alpha hA hK) alpha,
    heigA, heigQ] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **Davis--Kahan 1970, Theorem 8.1 (ii), lower block, on the printed block
eigenvalue lists.** -/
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
  have heigA := approximationNumber_lowerBlockCompression_eq_eigenvalues hA P alpha delta
    (lowerBlockShift_nonneg A P hdelta.le hA hPlow) i
  have heigQ := approximationNumber_lowerBlockCompression_eq_eigenvalues (hA.add hK)
    (branch A K alpha hA hK) alpha delta
    (theorem8_1_perturbedLowerBlockShift_nonneg A K P hdelta hA hK hAP hPlow
      hPhigh hKP hKPperp)
    (Fin.cast (theorem8_1_finrank_branch_eq A K P hdelta hA hK hAP
      hPlow hPhigh hKP hKPperp) i)
  simp only [Fin.val_cast] at heigQ
  have h := theorem8_1_lowerApproximationRepulsion_angle A K P hdelta hA hK hAP
    hPlow hPhigh hKP hKPperp (i : ℕ)
  rw [← approximationNumber_lowerBlockCompression A P alpha delta,
    ← approximationNumber_lowerBlockCompression (A + K) (branch A K alpha hA hK) alpha delta,
    heigA, heigQ] at h
  exact h

/-! ### Part (iii) with the gauge at the block dimension -/

set_option maxHeartbeats 1000000 in
/-- **Davis--Kahan 1970, Theorem 8.1 (iii), upper block, with the symmetric gauge
at the block dimension.**

`Φ(α₁ − α, …, α_n − α) ≤ Φ((λ₁ − α)cos²θ₁, …, (λ_n − α)cos²θ_n)` where `n` is the
dimension of the block `Pᗮ` — the number of eigenvalues `A₁` has — and not the
ambient dimension.  The majorization the proof runs on is established at the
ambient dimension and restricted here, which is legitimate because the block
sequences are the ambient ones on an initial segment of indices. -/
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
  have hle : finrank ℂ (Pᗮ : Submodule ℂ H) ≤ finrank ℂ H := Submodule.finrank_le _
  have hmaj := theorem8_1_upperWeightedWeakMajorization A K P hdelta hA hK hAP hPlow
    hPhigh hKP hKPperp
  have hgauge := (TauCeti.IsWeaklyMajorizedBy.apply_le · hPhi) (weaklyMajorized_comp_castLE hle hmaj)
  simp only [Fin.val_castLE] at hgauge
  have hfA : (fun i : Fin (finrank ℂ (Pᗮ : Submodule ℂ H)) =>
      ((upperBlockShift A P alpha).singularValue (i : ℕ) : ℝ))
      = fun i => (isSymmetric_upperBlockCompression hA P alpha).eigenvalues rfl i := by
    funext i
    rw [← approximationNumber_upperBlockCompression A P alpha]
    exact approximationNumber_upperBlockCompression_eq_eigenvalues hA P alpha
      (upperBlockShift_nonneg A P hdelta.le hA hPhigh) i
  have hfQ : (fun i : Fin (finrank ℂ (Pᗮ : Submodule ℂ H)) =>
      ((upperBlockShift (A + K) (branch A K alpha hA hK) alpha).singularValue (i : ℕ) : ℝ) *
        ((cosineBlock P (branch A K alpha hA hK)).singularValue (i : ℕ) : ℝ) ^ 2)
      = fun i => (isSymmetric_upperBlockCompression (hA.add hK)
            (branch A K alpha hA hK) alpha).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq A K P hdelta hA hK hAP
            hPlow hPhigh hKP hKPperp) i) *
          Submodule.principalCosines Pᗮ (branch A K alpha hA hK)ᗮ (i : ℕ) ^ 2 := by
    funext i
    have heigQ := approximationNumber_upperBlockCompression_eq_eigenvalues (hA.add hK)
      (branch A K alpha hA hK) alpha
      (theorem8_1_perturbedUpperBlockShift_nonneg A K P hdelta hA hK hAP hPlow
        hPhigh hKP hKPperp)
      (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq A K P hdelta hA hK hAP
        hPlow hPhigh hKP hKPperp) i)
    simp only [Fin.val_cast] at heigQ
    rw [← approximationNumber_upperBlockCompression (A + K) (branch A K alpha hA hK) alpha,
      heigQ, approximationNumber_cosineBlock_eq_principalCosines]
  exact (congrArg (fun f => Phi f) hfA.symm).trans_le
    (hgauge.trans_eq (congrArg (fun f => Phi f) hfQ))

set_option maxHeartbeats 1000000 in
/-- **Davis--Kahan 1970, Theorem 8.1 (iii), lower block, with the symmetric gauge
at the block dimension.** -/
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
  have hle : finrank ℂ (P : Submodule ℂ H) ≤ finrank ℂ H := Submodule.finrank_le _
  have hmaj := theorem8_1_lowerWeightedWeakMajorization A K P hdelta hA hK hAP hPlow
    hPhigh hKP hKPperp
  have hgauge := (TauCeti.IsWeaklyMajorizedBy.apply_le · hPhi) (weaklyMajorized_comp_castLE hle hmaj)
  simp only [Fin.val_castLE] at hgauge
  have hfA : (fun i : Fin (finrank ℂ (P : Submodule ℂ H)) =>
      ((lowerBlockShift A P alpha delta).singularValue (i : ℕ) : ℝ))
      = fun i => (isSymmetric_lowerBlockCompression hA P alpha delta).eigenvalues rfl i := by
    funext i
    rw [← approximationNumber_lowerBlockCompression A P alpha delta]
    exact approximationNumber_lowerBlockCompression_eq_eigenvalues hA P alpha delta
      (lowerBlockShift_nonneg A P hdelta.le hA hPlow) i
  have hfQ : (fun i : Fin (finrank ℂ (P : Submodule ℂ H)) =>
      ((lowerBlockShift (A + K) (branch A K alpha hA hK) alpha delta
        ).singularValue (i : ℕ) : ℝ) *
        ((lowerCosineBlock P (branch A K alpha hA hK)).singularValue (i : ℕ) : ℝ) ^ 2)
      = fun i => (isSymmetric_lowerBlockCompression (hA.add hK)
            (branch A K alpha hA hK) alpha delta).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_branch_eq A K P hdelta hA hK hAP
            hPlow hPhigh hKP hKPperp) i) *
          Submodule.principalCosines P (branch A K alpha hA hK) (i : ℕ) ^ 2 := by
    funext i
    have heigQ := approximationNumber_lowerBlockCompression_eq_eigenvalues (hA.add hK)
      (branch A K alpha hA hK) alpha delta
      (theorem8_1_perturbedLowerBlockShift_nonneg A K P hdelta hA hK hAP hPlow
        hPhigh hKP hKPperp)
      (Fin.cast (theorem8_1_finrank_branch_eq A K P hdelta hA hK hAP
        hPlow hPhigh hKP hKPperp) i)
    simp only [Fin.val_cast] at heigQ
    rw [← approximationNumber_lowerBlockCompression (A + K) (branch A K alpha hA hK)
      alpha delta, heigQ, approximationNumber_lowerCosineBlock_eq_principalCosines]
  exact (congrArg (fun f => Phi f) hfA.symm).trans_le
    (hgauge.trans_eq (congrArg (fun f => Phi f) hfQ))

end Complex

/-! ### Parts (ii) and (iii) on the block eigenvalue lists, over `ℝ` -/

section Real

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (A K : E →L[ℝ] E) (P : Submodule ℝ E)

set_option maxHeartbeats 1000000 in
/-- **Theorem 8.1 (ii), upper block, on the printed block eigenvalue lists, over
a real Hilbert space.** -/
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
  have heigA := approximationNumber_upperBlockCompression_eq_eigenvalues hA P alpha
    (upperBlockShift_nonneg A P hdelta.le hA
      (by simpa only [RCLike.re_to_real] using hPhigh)) i
  have heigQ := approximationNumber_upperBlockCompression_eq_eigenvalues (hA.add hK)
    (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp) alpha
    (theorem8_1_perturbedUpperBlockShift_nonneg_real A K P hdelta hA hK hAP
        hPlow hPhigh hKP hKPperp)
    (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq_real A K P hdelta hA hK hAP
        hPlow hPhigh hKP hKPperp) i)
  simp only [Fin.val_cast] at heigQ
  have h := theorem8_1_upperApproximationRepulsion_angle_real A K P hdelta hA hK hAP
      hPlow hPhigh hKP hKPperp (i : ℕ)
  rw [← approximationNumber_upperBlockCompression A P alpha,
    ← approximationNumber_upperBlockCompression (A + K) (canonicalLowBranchReal A K P hdelta hA hK
        hAP hPlow
          hPhigh hKP hKPperp) alpha,
    heigA, heigQ] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **Theorem 8.1 (ii), lower block, on the printed block eigenvalue lists, over
a real Hilbert space.** -/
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
  have heigA := approximationNumber_lowerBlockCompression_eq_eigenvalues hA P alpha delta
    (lowerBlockShift_nonneg A P hdelta.le hA
      (by simpa only [RCLike.re_to_real] using hPlow)) i
  have heigQ := approximationNumber_lowerBlockCompression_eq_eigenvalues (hA.add hK)
    (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp) alpha delta
    (theorem8_1_perturbedLowerBlockShift_nonneg_real A K P hdelta hA hK hAP
        hPlow hPhigh hKP hKPperp)
    (Fin.cast (theorem8_1_finrank_branch_eq_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp) i)
  simp only [Fin.val_cast] at heigQ
  have h := theorem8_1_lowerApproximationRepulsion_angle_real A K P hdelta hA hK hAP
      hPlow hPhigh hKP hKPperp (i : ℕ)
  rw [← approximationNumber_lowerBlockCompression A P alpha delta,
    ← approximationNumber_lowerBlockCompression (A + K) (canonicalLowBranchReal A K P hdelta hA hK
        hAP hPlow
          hPhigh hKP hKPperp) alpha delta,
    heigA, heigQ] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **Theorem 8.1 (iii), upper block, with the symmetric gauge at the block
dimension, over a real Hilbert space.** -/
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
  have hle : finrank ℝ (Pᗮ : Submodule ℝ E) ≤ finrank ℝ E := Submodule.finrank_le _
  have hmaj := theorem8_1_upperWeightedWeakMajorization_real A K P hdelta hA hK hAP
      hPlow hPhigh hKP hKPperp
  have hgauge := (TauCeti.IsWeaklyMajorizedBy.apply_le · hPhi) (weaklyMajorized_comp_castLE hle hmaj)
  simp only [Fin.val_castLE] at hgauge
  have hfA : (fun i : Fin (finrank ℝ (Pᗮ : Submodule ℝ E)) =>
      ((upperBlockShift A P alpha).singularValue (i : ℕ) : ℝ))
      = fun i => (isSymmetric_upperBlockCompression hA P alpha).eigenvalues rfl i := by
    funext i
    rw [← approximationNumber_upperBlockCompression A P alpha]
    exact approximationNumber_upperBlockCompression_eq_eigenvalues hA P alpha
      (upperBlockShift_nonneg A P hdelta.le hA
        (by simpa only [RCLike.re_to_real] using hPhigh)) i
  have hfQ : (fun i : Fin (finrank ℝ (Pᗮ : Submodule ℝ E)) =>
      ((upperBlockShift (A + K) (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
            hPhigh hKP hKPperp) alpha).singularValue (i : ℕ) : ℝ) *
        ((cosineBlock P (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
              hPhigh hKP hKPperp)).singularValue (i : ℕ) : ℝ) ^ 2)
      = fun i => (isSymmetric_upperBlockCompression (hA.add hK)
          (canonicalLowBranchReal A K P hdelta hA hK
          hAP hPlow
            hPhigh hKP hKPperp) alpha).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq_real A K P hdelta hA hK hAP
              hPlow hPhigh hKP hKPperp) i) *
          Submodule.principalCosines Pᗮ (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
                hPhigh hKP hKPperp)ᗮ (i : ℕ) ^ 2 := by
    funext i
    have heigQ := approximationNumber_upperBlockCompression_eq_eigenvalues (hA.add hK)
      (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp) alpha
      (theorem8_1_perturbedUpperBlockShift_nonneg_real A K P hdelta hA hK hAP
          hPlow hPhigh hKP hKPperp)
      (Fin.cast (theorem8_1_finrank_orthogonal_branch_eq_real A K P hdelta hA hK hAP
          hPlow hPhigh hKP hKPperp) i)
    simp only [Fin.val_cast] at heigQ
    rw [← approximationNumber_upperBlockCompression (A + K)
        (canonicalLowBranchReal A K P hdelta hA hK
        hAP hPlow
          hPhigh hKP hKPperp) alpha, heigQ,
      approximationNumber_cosineBlock_eq_principalCosines]
  exact (congrArg (fun f => Phi f) hfA.symm).trans_le
    (hgauge.trans_eq (congrArg (fun f => Phi f) hfQ))

set_option maxHeartbeats 1000000 in
/-- **Theorem 8.1 (iii), lower block, with the symmetric gauge at the block
dimension, over a real Hilbert space.** -/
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
  have hle : finrank ℝ (P : Submodule ℝ E) ≤ finrank ℝ E := Submodule.finrank_le _
  have hmaj := theorem8_1_lowerWeightedWeakMajorization_real A K P hdelta hA hK hAP
      hPlow hPhigh hKP hKPperp
  have hgauge := (TauCeti.IsWeaklyMajorizedBy.apply_le · hPhi) (weaklyMajorized_comp_castLE hle hmaj)
  simp only [Fin.val_castLE] at hgauge
  have hfA : (fun i : Fin (finrank ℝ (P : Submodule ℝ E)) =>
      ((lowerBlockShift A P alpha delta).singularValue (i : ℕ) : ℝ))
      = fun i => (isSymmetric_lowerBlockCompression hA P alpha delta).eigenvalues rfl i := by
    funext i
    rw [← approximationNumber_lowerBlockCompression A P alpha delta]
    exact approximationNumber_lowerBlockCompression_eq_eigenvalues hA P alpha delta
      (lowerBlockShift_nonneg A P hdelta.le hA
        (by simpa only [RCLike.re_to_real] using hPlow)) i
  have hfQ : (fun i : Fin (finrank ℝ (P : Submodule ℝ E)) =>
      ((lowerBlockShift (A + K) (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
            hPhigh hKP hKPperp) alpha delta).singularValue (i : ℕ) : ℝ) *
        ((lowerCosineBlock P (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
              hPhigh hKP hKPperp)).singularValue (i : ℕ) : ℝ) ^ 2)
      = fun i => (isSymmetric_lowerBlockCompression (hA.add hK)
          (canonicalLowBranchReal A K P hdelta hA hK
          hAP hPlow
            hPhigh hKP hKPperp) alpha delta
            ).eigenvalues rfl
          (Fin.cast (theorem8_1_finrank_branch_eq_real A K P hdelta hA hK hAP
              hPlow hPhigh hKP hKPperp) i) *
          Submodule.principalCosines P (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
                hPhigh hKP hKPperp) (i : ℕ) ^ 2 := by
    funext i
    have heigQ := approximationNumber_lowerBlockCompression_eq_eigenvalues (hA.add hK)
      (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp) alpha delta
      (theorem8_1_perturbedLowerBlockShift_nonneg_real A K P hdelta hA hK hAP
          hPlow hPhigh hKP hKPperp)
      (Fin.cast (theorem8_1_finrank_branch_eq_real A K P hdelta hA hK hAP
          hPlow hPhigh hKP hKPperp) i)
    simp only [Fin.val_cast] at heigQ
    rw [← approximationNumber_lowerBlockCompression (A + K)
        (canonicalLowBranchReal A K P hdelta hA hK
        hAP hPlow
          hPhigh hKP hKPperp) alpha delta, heigQ,
      approximationNumber_lowerCosineBlock_eq_principalCosines]
  exact (congrArg (fun f => Phi f) hfA.symm).trans_le
    (hgauge.trans_eq (congrArg (fun f => Phi f) hfQ))

end Real

/-! ### An approximation-number extension of part (ii)

Part (ii) is printed "in finite dimensions … with the analogous lower-block
statement **and natural infinite-dimensional extensions**".  Part (iii) carries
no such clause.  So the phrase is Davis and Kahan's, and it is about (ii) alone.

**It does not identify a unique formal proposition, and nothing below claims to
be it.**  Section 1 offers two candidate readings of "the eigenvalues" in
infinite dimensions and does not choose: it gives the minimax sequence (1.10) and
says "the same minimax expression makes sense for general bounded operators", and
then says that *in the noncompact case spectral-multiplicity language may be more
appropriate*.  Theorem 8.1 prints no infinite-dimensional formula.  The counted
content of (ii) is therefore the finite-dimensional inequality, and the extension
phrase is a source assertion that is **accounted for by classification, not
discharged by proof** — see `dev/davis-kahan-1970-source-atom-inventory.json`
under `DK-8.1-thm.part-ii-eigenvalue`.

What follows is one concrete extension, offered as such: the printed inequality
on the blocks themselves with the ordered eigenvalue lists replaced by the
minimax sequence, no dimension hypothesis, bounded operators.  It is consistent
with Section 1's own machinery — for a positive operator in finite dimensions the
minimax sequence *is* the sorted eigenvalue list
(`approximationNumber_eq_eigenvalues_of_isPositive`), and every block here is
positive under Theorem 8.1's hypotheses — so it agrees with the printed statement
wherever both are defined.  It is **not** registered as source-exact evidence for
the phrase, and it is not evidence that this is what Davis and Kahan had in mind.

`‖C₁‖₁` is read here as the operator norm of the cosine block, its largest
singular value; `norm_cosineBlock_eq_principalCosines_zero` is the identification
with the largest principal cosine, and it needs finite dimension. -/

section ApproximationNumberExtension

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A K : H →L[ℂ] H) (P : Submodule ℂ H)

/-- **An approximation-number extension of Theorem 8.1 (ii), upper block, over
`ℂ`.**

The printed inequality on the blocks themselves, with the ordered eigenvalue
lists replaced by the minimax sequence (1.10), and no dimension hypothesis.  In
finite dimensions it specializes to the printed statement,
`theorem8_1_upperEigenvalueRepulsion_blockSourceExact`.

This is *an* extension, not *the* extension: the source asserts that natural
infinite-dimensional extensions exist without printing one, and Section 1 leaves
open whether the minimax sequence or spectral-multiplicity data is the right
object in the noncompact case.  See the section docstring. -/
theorem theorem8_1_upperApproximationRepulsion_blockExtension
    [TopologicalSpace.SeparableSpace H] [P.HasOrthogonalProjection]
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (n : ℕ) :
    ((upperBlockCompression A P alpha).singularValue n : ℝ) ≤
      ‖cosineBlock P (branch A K alpha hA hK)‖ ^ 2 *
        ((upperBlockCompression (A + K) (branch A K alpha hA hK) alpha
          ).singularValue n : ℝ) := by
  rw [approximationNumber_upperBlockCompression A P alpha,
    approximationNumber_upperBlockCompression (A + K) (branch A K alpha hA hK) alpha]
  exact theorem8_1_upperApproximationRepulsion A K P hdelta hA hK hAP hPlow hPhigh
    hKP hKPperp n

/-- **An approximation-number extension of Theorem 8.1 (ii), lower block, over
`ℂ`.** -/
theorem theorem8_1_lowerApproximationRepulsion_blockExtension
    [TopologicalSpace.SeparableSpace H] [P.HasOrthogonalProjection]
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (n : ℕ) :
    ((lowerBlockCompression A P alpha delta).singularValue n : ℝ) ≤
      ‖lowerCosineBlock P (branch A K alpha hA hK)‖ ^ 2 *
        ((lowerBlockCompression (A + K) (branch A K alpha hA hK) alpha delta
          ).singularValue n : ℝ) := by
  rw [approximationNumber_lowerBlockCompression A P alpha delta,
    approximationNumber_lowerBlockCompression (A + K) (branch A K alpha hA hK)
      alpha delta]
  exact theorem8_1_lowerApproximationRepulsion A K P hdelta hA hK hAP hPlow hPhigh
    hKP hKPperp n

end ApproximationNumberExtension

section ApproximationNumberExtensionReal

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (A K : E →L[ℝ] E) (P : Submodule ℝ E)

/-- **An approximation-number extension of Theorem 8.1 (ii), upper block, over
`ℝ`.** -/
theorem theorem8_1_upperApproximationRepulsion_blockExtension_real
    [TopologicalSpace.SeparableSpace E] [P.HasOrthogonalProjection]
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (n : ℕ) :
    ((upperBlockCompression A P alpha).singularValue n : ℝ) ≤
      ‖cosineBlock P (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh
        hKP hKPperp)‖ ^ 2 *
        ((upperBlockCompression (A + K)
          (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp)
          alpha).singularValue n : ℝ) := by
  rw [approximationNumber_upperBlockCompression A P alpha,
    approximationNumber_upperBlockCompression (A + K)
      (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp) alpha]
  exact theorem8_1_upperApproximationRepulsion_real A K P hdelta hA hK hAP hPlow
    hPhigh hKP hKPperp n

/-- **An approximation-number extension of Theorem 8.1 (ii), lower block, over
`ℝ`.** -/
theorem theorem8_1_lowerApproximationRepulsion_blockExtension_real
    [TopologicalSpace.SeparableSpace E] [P.HasOrthogonalProjection]
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P)
    (n : ℕ) :
    ((lowerBlockCompression A P alpha delta).singularValue n : ℝ) ≤
      ‖lowerCosineBlock P (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
        hPhigh hKP hKPperp)‖ ^ 2 *
        ((lowerBlockCompression (A + K)
          (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp)
          alpha delta).singularValue n : ℝ) := by
  rw [approximationNumber_lowerBlockCompression A P alpha delta,
    approximationNumber_lowerBlockCompression (A + K)
      (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp)
      alpha delta]
  exact theorem8_1_lowerApproximationRepulsion_real A K P hdelta hA hK hAP hPlow
    hPhigh hKP hKPperp n

end ApproximationNumberExtensionReal

end

end Section8
end DavisKahan1970
end TauCeti
