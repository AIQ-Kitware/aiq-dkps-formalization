/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.RealTwoPhaseAngular
public import DavisKahan.FiniteDimensional.DirectRotation.RealFourSchatten

/-! # The paired lower bound for a realified two-phase unitary -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open _root_.Matrix Set Polynomial
open SchattenPhaseTransition

local notation "phase" => (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))

private theorem singularValues_eq_of_mul_transpose_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {X Y : Matrix n m ℝ} (h : X * Xᵀ = Y * Yᵀ) :
    X.toEuclideanLin.singularValues = Y.toEuclideanLin.singularValues := by
  have hg := congrArg Matrix.toEuclideanLin h
  simp only [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_mul_conjTranspose] at hg
  rw [← LinearMap.singularValues_adjoint X.toEuclideanLin,
    ← LinearMap.singularValues_adjoint Y.toEuclideanLin]
  apply LinearMap.singularValues_eq_of_norm_apply_eq
  intro x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(X.toEuclideanLin.adjoint.toContinuousLinearMap) x‖ ^ 2 =
    ‖(Y.toEuclideanLin.adjoint.toContinuousLinearMap) x‖ ^ 2
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left,
    ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left]
  simp only [LinearMap.adjoint_toContinuousLinearMap, ContinuousLinearMap.adjoint_adjoint]
  exact congrArg (fun F : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n =>
    inner ℝ (F x) x) hg

/-- The principal-angle bounds for a transporter that realifies a complex
two-phase unitary. The target is given in its cosine–sine coordinates. -/
theorem realify_transport_angular_bounds (U Z : unitaryGroup (Fin 2) ℂ)
    (m a h d : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) (hm : m + a ≤ Real.pi)
    (hd : 0 ≤ d) (hdh : d ≤ h) (hhd : h + d ≤ Real.pi / 2)
    (hU : (U : Matrix (Fin 2) (Fin 2) ℂ) = (Z : Matrix _ _ ℂ) *
      diagonal ![phase (m + a), phase (m - a)] * star (Z : Matrix _ _ ℂ))
    (htrans : let W := (U : Matrix (Fin 2) (Fin 2) ℂ).realify
      W * fourSourceProjection * Wᵀ =
        fourCSRotation ![h + d, h - d] * fourSourceProjection *
          (fourCSRotation ![h + d, h - d])ᵀ) :
    h + d ≤ m + a ∧ 2 * h ≤ 2 * m := by
  let C := (U : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re
  let D := diagonal (fun i : Fin 2 => Real.cos (![h + d, h - d] i))
  have hrealify : (U : Matrix (Fin 2) (Fin 2) ℂ).realify =
      fromBlocks C (-((U : Matrix (Fin 2) (Fin 2) ℂ).map Complex.im))
        ((U : Matrix (Fin 2) (Fin 2) ℂ).map Complex.im) C := by
    ext (i | i) (j | j)
    all_goals simp [C]
  have hGram : C * Cᵀ = D * Dᵀ := by
    dsimp only at htrans
    rw [hrealify] at htrans
    have htop := congrArg Matrix.toBlocks₁₁ htrans
    simpa [fourSourceProjection, fourCSRotation, fromBlocks_transpose,
      fromBlocks_multiply, C, D] using htop
  have hσ := singularValues_eq_of_mul_transpose_eq hGram
  have hcos (x : ℝ) (hx : x ∈ Icc 0 (Real.pi / 2)) :
      ‖Real.cos x‖ = Real.cos x := Real.norm_of_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
  have hu : h - d ∈ Icc 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hv : h + d ∈ Icc 0 (Real.pi / 2) := ⟨by linarith, hhd⟩
  have hr : Antitone (fun i : Fin 2 => ‖Real.cos (![h + d, h - d] (Fin.revPerm i))‖) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · change ‖Real.cos (h + d)‖ ≤ ‖Real.cos (h - d)‖
      rw [hcos _ hu, hcos _ hv]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (hhd.trans (by linarith [Real.pi_pos]))
        (by linarith)
    · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim
    · rfl
  have hσr (i : Fin 2) : C.toEuclideanLin.singularValues i =
      ‖Real.cos (![h + d, h - d] (Fin.revPerm i))‖ := by
    rw [hσ]
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ) _ Fin.revPerm hr i
  have hzero : Real.arccos (C.toEuclideanLin.singularValues (0 : ℕ)) = h - d := by
    change Real.arccos (C.toEuclideanLin.singularValues ((0 : Fin 2) : ℕ)) = _
    rw [hσr]
    change Real.arccos ‖Real.cos (h - d)‖ = _
    rw [hcos _ hu, Real.arccos_cos hu.1 (hu.2.trans (by linarith [Real.pi_pos]))]
  have hone : Real.arccos (C.toEuclideanLin.singularValues (1 : ℕ)) = h + d := by
    change Real.arccos (C.toEuclideanLin.singularValues ((1 : Fin 2) : ℕ)) = _
    rw [hσr]
    change Real.arccos ‖Real.cos (h + d)‖ = _
    rw [hcos _ hv, Real.arccos_cos hv.1 (hv.2.trans (by linarith [Real.pi_pos]))]
  obtain ⟨hmax, hsum⟩ := real_part_singular_angle_bounds U Z m a ha ham hm hU
  change (∀ i : Fin 2, Real.arccos (C.toEuclideanLin.singularValues i) ≤ _) at hmax
  change (∑ i : Fin 2, Real.arccos (C.toEuclideanLin.singularValues i)) ≤ _ at hsum
  have hmax1 := hmax 1
  change Real.arccos (C.toEuclideanLin.singularValues (1 : ℕ)) ≤ _ at hmax1
  rw [hone] at hmax1
  rw [Fin.sum_univ_two] at hsum
  change Real.arccos (C.toEuclideanLin.singularValues (0 : ℕ)) +
    Real.arccos (C.toEuclideanLin.singularValues (1 : ℕ)) ≤ _ at hsum
  rw [hzero, hone] at hsum
  exact ⟨hmax1, by linarith⟩

/-- A realified unitary with same-sign phases has at least the optimal
paired edge cost whenever its phases satisfy the two angular bounds. -/
theorem fourEdgeCost_le_realify_displacement (U Z : unitaryGroup (Fin 2) ℂ)
    (p h d m a : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (ha : 0 ≤ a) (ham : a ≤ m) (hm : m + a ≤ Real.pi)
    (hd : 0 ≤ d) (hdh : d ≤ h) (hh : h ≤ Real.pi / 2)
    (hmax : h + d ≤ m + a) (hsum : 2 * h ≤ 2 * m)
    (hU : (U : Matrix (Fin 2) (Fin 2) ℂ) = (Z : Matrix _ _ ℂ) *
      diagonal ![phase (m + a), phase (m - a)] * star (Z : Matrix _ _ ℂ)) :
    2 * phasePower p h (max d (optimalPhase p h)) ≤
      fourDisplacementCost (fun s => s ^ p) (U : Matrix (Fin 2) (Fin 2) ℂ).realify := by
  have hpoly : (U : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (X - C (phase (m + a))) * (X - C (phase (m - a))) := by
    rw [hU, Matrix.charpoly_mul_comm, ← mul_assoc,
      mem_unitaryGroup_iff'.mp Z.property, Matrix.one_mul, charpoly_diagonal, Fin.prod_univ_two]
    rfl
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 Real.pi) : ‖1 - phase t‖ = phaseChord t := by
    change ‖1 - Complex.exp (↑t * Complex.I)‖ = _
    rw [norm_sub_rev, mul_comm (↑t : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])))
  have hmplus : m + a ∈ Icc 0 Real.pi := ⟨by linarith, hm⟩
  have hmminus : m - a ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hcost : fourDisplacementCost (fun s => s ^ p) (U : Matrix (Fin 2) (Fin 2) ℂ).realify =
      2 * (phaseChord (m + a) ^ p + phaseChord (m - a) ^ p) := by
    unfold fourDisplacementCost
    change (∑ i : Fin (Fintype.card (Fin 2 ⊕ Fin 2)),
      ((LinearMap.id - (U : Matrix (Fin 2) (Fin 2) ℂ).realify.toEuclideanLin).singularValues i)^p) = _
    rw [sum_displacement_singularValues_realify_unitary U (fun s => s ^ p)]
    rw [hpoly, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
    simp only [roots_X_sub_C, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_singleton, hnorm _ hmplus, hnorm _ hmminus]
    ring
  obtain ⟨eta, heta, hplus, hminus⟩ := exists_edge_phases_le_of_angular_bounds h d
    (m + a) (m - a) hdh (by linarith) hmax (by linarith)
  have hmon := fourPhasePenalty_monotoneOn (fun s => s ^ p)
    (fun _ hx _ _ hxy => Real.rpow_le_rpow hx.1 hxy (by linarith))
  have hip : h + eta ∈ Icc 0 Real.pi := ⟨by linarith [heta.1], by linarith [heta.2]⟩
  have him : h - eta ∈ Icc 0 Real.pi :=
    ⟨by linarith [heta.2], by linarith [heta.1, Real.pi_pos]⟩
  have hpbound := hmon hip hmplus hplus
  have hmbound := hmon him hmminus hminus
  have hphase (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
      fourPhasePenalty (fun s => s ^ p) t = phaseChord t ^ p := by
    rw [fourPhasePenalty, sqrt_displacement_chord_eq_two_sin_half t ht]
    rfl
  rw [hphase _ hip, hphase _ hmplus] at hpbound
  rw [hphase _ him, hphase _ hmminus] at hmbound
  rw [hcost]
  have hopt := (phasePower_clipped_optimalPhase p h d hp1 hp2 hd hdh hh).2 heta
  change phasePower p h (max d (optimalPhase p h)) ≤ phasePower p h eta at hopt
  refine (mul_le_mul_of_nonneg_left hopt (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  unfold phasePower
  exact mul_le_mul_of_nonneg_left (add_le_add hpbound hmbound) (by norm_num)

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
