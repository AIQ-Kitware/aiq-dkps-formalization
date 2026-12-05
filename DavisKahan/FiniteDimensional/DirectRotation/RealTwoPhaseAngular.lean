/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.RealificationSingularValues
public import TauCeti.Analysis.Matrix.Normal
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import ForTauCeti.Analysis.InnerProductSpace.NormalCharpolyCost

/-! # Angular bounds from two complex eigenphases -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open _root_.Matrix Set
open scoped Matrix.Norms.L2Operator

local notation "phase" => (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_neg (a : ℝ) : phase (-a) = (phase a)⁻¹ := by
  simp only [Complex.ofReal_neg, neg_mul, Complex.exp_neg]

private theorem norm_phase_sub_one (t : ℝ) (ht : |t| ≤ Real.pi) :
    ‖phase t - 1‖ = 2 * Real.sin (|t| / 2) := by
  change ‖Complex.exp (↑t * Complex.I) - 1‖ = _
  rw [mul_comm (↑t : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by rw [abs_of_nonneg h] at ht; linarith [Real.pi_pos]))]
  · rw [abs_of_neg h] at ht ⊢
    rw [neg_div, Real.sin_neg, abs_of_nonpos
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [Real.pi_pos]))]

private theorem phase_sub_cos (t : ℝ) :
    ‖phase t - (Real.cos t : ℂ)‖ = |Real.sin t| := by
  change ‖Complex.exp (↑t * Complex.I) - ↑(Real.cos t)‖ = _
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, add_sub_cancel_left, norm_mul,
    Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]

private theorem sub_scalar_eq_of_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (Z : unitaryGroup n ℂ) (d : n → ℂ)
    (h : U = (Z : Matrix n n ℂ) * diagonal d * star (Z : Matrix n n ℂ)) (c : ℂ) :
    U - c • 1 = (Z : Matrix n n ℂ) * diagonal (fun i => d i - c) * star (Z : Matrix n n ℂ) := by
  rw [h, ← diagonal_sub, mul_sub, sub_mul, ← smul_one_eq_diagonal,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, (mem_unitaryGroup_iff.mp Z.property)]

private theorem spectral_mul_transpose (V : unitaryGroup (Fin 2) ℂ)
    (hdet : (V : Matrix (Fin 2) (Fin 2) ℂ).det = 1)
    (a : ℝ) (ha : a ∈ Icc 0 (Real.pi / 2))
    (hcenter : ‖(V : Matrix (Fin 2) (Fin 2) ℂ) - (Real.cos a : ℂ) • 1‖ ≤ Real.sin a) :
    ∃ (t : ℝ) (Z : unitaryGroup (Fin 2) ℂ),
      |t| ≤ 2 * a ∧
      (V : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ)ᵀ =
        (Z : Matrix _ _ ℂ) * diagonal ![phase t, phase (-t)] * star (Z : Matrix _ _ ℂ) := by
  let A := (V : Matrix (Fin 2) (Fin 2) ℂ)
  let T := A * Aᵀ
  have hT : T ∈ unitaryGroup (Fin 2) ℂ :=
    (unitaryGroup (Fin 2) ℂ).mul_mem V.property
      (transpose_mem_unitaryGroup_iff.mpr V.property)
  have hTdet : T.det = 1 := by simp [T, A, det_mul, det_transpose, hdet]
  have hbound : ‖T - 1‖ ≤ 2 * Real.sin a := by
    let c : Matrix (Fin 2) (Fin 2) ℂ := (Real.cos a : ℂ) • 1
    have hstar : star c = c := by simp [c]
    have htr : cᵀ = c := by simp [c]
    have hv : A * star A = 1 := mem_unitaryGroup_iff.mp V.property
    have hdiff : T - 1 = A * ((A - c)ᵀ - star (A - c)) := by
      rw [transpose_sub, star_sub, hstar, htr, mul_sub]
      simp only [T, mul_sub]
      rw [hv]
      abel
    rw [hdiff, CStarRing.norm_coe_unitary_mul V]
    calc
      _ ≤ ‖(A - c)ᵀ‖ + ‖star (A - c)‖ := norm_sub_le _ _
      _ = ‖A - c‖ + ‖A - c‖ := by rw [l2_opNorm_transpose, norm_star]
      _ ≤ _ := by linarith
  have : IsStarNormal T := ⟨hT.1.trans hT.2.symm⟩
  obtain ⟨Z, hZ, d, hd⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal T
  let Z' : unitaryGroup (Fin 2) ℂ := ⟨Z, hZ⟩
  have hZZ := mem_unitaryGroup_iff.mp hZ
  have hrepr : T = Z * diagonal d * star Z := by
    rw [← hd, ← mul_assoc, ← mul_assoc, hZZ, one_mul, mul_assoc, hZZ, mul_one]
  have hdU : diagonal d ∈ unitaryGroup (Fin 2) ℂ := by
    rw [← hd]
    exact (unitaryGroup (Fin 2) ℂ).mul_mem
      ((unitaryGroup (Fin 2) ℂ).mul_mem (Unitary.star_mem hZ) hT) hZ
  have hnorm : ‖d 0‖ = 1 := by
    have h := (show d ∈ unitary ((Fin 2) → ℂ) from diagonal_mem_unitary.mp hdU).2
    have h0 : d 0 * star (d 0) = 1 := congrFun h 0
    have h1 := congrArg norm h0
    simp only [norm_mul, norm_star, norm_one] at h1
    nlinarith [norm_nonneg (d 0)]
  let t := (d 0).arg
  have hd0 : d 0 = phase t := by
    simpa only [hnorm, Complex.ofReal_one, one_mul] using
      (Complex.norm_mul_exp_arg_mul_I (d 0)).symm
  have hprod : d 0 * d 1 = 1 := by
    have hh := congrArg Matrix.det hd
    rw [det_mul, det_mul, hTdet, mul_one, det_diagonal, Fin.prod_univ_two,
      ← det_mul, mem_unitaryGroup_iff'.mp hZ, det_one] at hh
    exact hh.symm
  have hd1 : d 1 = phase (-t) := by
    rw [phase_neg, ← hd0]
    have hn : d 0 ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)
    exact (eq_div_iff hn).mpr (by rw [mul_comm, hprod]) |>.trans (one_div _)
  have hdiag : ‖diagonal (fun i => d i - 1)‖ = ‖T - 1‖ := by
    have hh := sub_scalar_eq_of_diagonal Z' d hrepr 1
    rw [one_smul] at hh
    rw [hh, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  have ht : |t| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hs := (norm_le_pi_norm (fun i => d i - 1) 0).trans
    ((l2_opNorm_diagonal _).symm.le.trans (hdiag.le.trans hbound))
  rw [hd0, norm_phase_sub_one t ht] at hs
  have ht2 : |t| / 2 ≤ a := by
    apply (Real.strictMonoOn_sin.le_iff_le
      ⟨by linarith [abs_nonneg t, Real.pi_pos], by linarith⟩
      ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩).mp
    linarith
  refine ⟨t, Z', by linarith, ?_⟩
  have he : d = ![phase t, phase (-t)] := by
    funext i
    fin_cases i
    · exact hd0
    · exact hd1
  exact hrepr.trans (congrArg (fun v : Fin 2 → ℂ => Z * diagonal v * star Z) he)

private theorem star_phase (t : ℝ) : star (phase t) = phase (-t) := by
  change star (Complex.exp (↑t * Complex.I)) = Complex.exp (↑(-t) * Complex.I)
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private theorem smul_phase_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (U : unitaryGroup n ℂ) :
    phase t • (U : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  have h : phase t * star (phase t) = 1 := by
    rw [star_phase, ← phase_add, add_neg_cancel]
    simp
  rw [mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h,
    one_smul, mem_unitaryGroup_iff.mp U.property]

private theorem center_two_phase_unitary (U Z : unitaryGroup (Fin 2) ℂ)
    (m a : ℝ) (ha : a ∈ Icc 0 (Real.pi / 2))
    (hU : (U : Matrix (Fin 2) (Fin 2) ℂ) = (Z : Matrix _ _ ℂ) *
      diagonal ![phase (m + a), phase (m - a)] * star (Z : Matrix _ _ ℂ)) :
    let V := phase (-m) • (U : Matrix (Fin 2) (Fin 2) ℂ)
    V.det = 1 ∧ ‖V - (Real.cos a : ℂ) • 1‖ ≤ Real.sin a := by
  dsimp only
  have hV : phase (-m) • (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (Z : Matrix _ _ ℂ) * diagonal ![phase a, phase (-a)] * star (Z : Matrix _ _ ℂ) := by
    rw [hU, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    have he : (phase (-m)) • ![phase (m + a), phase (m - a)] =
        ![phase a, phase (-a)] := by
      funext i
      have hpa : -m + (m + a) = a := by ring
      have hma : -m + (m - a) = -a := by ring
      fin_cases i
      · exact (phase_add _ _).symm.trans (congrArg phase hpa)
      · exact (phase_add _ _).symm.trans (congrArg phase hma)
    rw [he]
  constructor
  · rw [hV, det_mul, det_mul, det_diagonal, Fin.prod_univ_two]
    change (↑Z : Matrix (Fin 2) (Fin 2) ℂ).det * (phase a * phase (-a)) *
      (star (↑Z : Matrix (Fin 2) (Fin 2) ℂ)).det = 1
    rw [← phase_add, add_neg_cancel]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [← det_mul, mem_unitaryGroup_iff.mp Z.property, det_one]
  · rw [sub_scalar_eq_of_diagonal Z _ hV, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    have hs : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1
      (ha.2.trans (by linarith [Real.pi_pos]))
    apply l2_opNorm_diagonal_le hs
    intro i
    fin_cases i
    · change ‖phase a - ↑(Real.cos a)‖ ≤ _
      rw [phase_sub_cos, abs_of_nonneg hs]
    · change ‖phase (-a) - ↑(Real.cos a)‖ ≤ _
      rw [← Real.cos_neg a, phase_sub_cos, Real.sin_neg, abs_neg, abs_of_nonneg hs]

private theorem real_part_eq_of_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) :
    let A := (U : Matrix n n ℂ)
    (A.map Complex.re).map Complex.ofRealHom =
      ((2 : ℂ)⁻¹ • (1 + A * Aᵀ)) * A.map star := by
  dsimp only
  let A := (U : Matrix n n ℂ)
  have hA : Aᵀ * A.map star = 1 := by
    change Aᵀ * star Aᵀ = 1
    exact mem_unitaryGroup_iff.mp (transpose_mem_unitaryGroup_iff.mpr U.property)
  change (A.map Complex.re).map Complex.ofRealHom = _
  rw [Matrix.smul_mul, add_mul, Matrix.one_mul, mul_assoc, hA, Matrix.mul_one]
  ext i j
  change (↑(A i j).re : ℂ) = (2 : ℂ)⁻¹ * (star (A i j) + A i j)
  apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im]; ring

private theorem phase_mean (t : ℝ) :
    (2 : ℂ)⁻¹ * (1 + phase (2 * t)) = phase t * (Real.cos t : ℂ) := by
  have h : phase t + phase (-t) = (2 : ℂ) * (Real.cos t : ℂ) := by
    rw [← star_phase]
    apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.cos_ofReal_re]; ring
  calc
    _ = (2 : ℂ)⁻¹ * (phase t * phase (-t) + phase t * phase t) := by
      rw [← phase_add, add_neg_cancel, two_mul, phase_add]
      simp
    _ = _ := by rw [← mul_add, add_comm (phase (-t)), h]; ring

/-- For a two-dimensional unitary with nonnegative eigenphases, the larger
folded singular angle of its real part is bounded by the larger phase, and
the sum of the folded angles is bounded by the sum of the phases. -/
theorem real_part_singular_angle_bounds (U Z : unitaryGroup (Fin 2) ℂ)
    (m a : ℝ) (ha : 0 ≤ a) (ham : a ≤ m) (hm : m + a ≤ Real.pi)
    (hU : (U : Matrix (Fin 2) (Fin 2) ℂ) = (Z : Matrix _ _ ℂ) *
      diagonal ![phase (m + a), phase (m - a)] * star (Z : Matrix _ _ ℂ)) :
    let C := ((U : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re).toEuclideanLin
    (∀ i : Fin 2, Real.arccos (C.singularValues i) ≤ m + a) ∧
      ∑ i : Fin 2, Real.arccos (C.singularValues i) ≤ 2 * m := by
  let A := (U : Matrix (Fin 2) (Fin 2) ℂ)
  let V : unitaryGroup (Fin 2) ℂ :=
    ⟨phase (-m) • A, smul_phase_mem_unitaryGroup (-m) U⟩
  have ha' : a ∈ Icc 0 (Real.pi / 2) := ⟨ha, by linarith⟩
  obtain ⟨hdet, hcenter⟩ := center_two_phase_unitary U Z m a ha' hU
  obtain ⟨t, W, ht, hT⟩ := spectral_mul_transpose V hdet a ha' hcenter
  let b : Fin 2 → ℝ := ![m + t / 2, m - t / 2]
  have hb (i : Fin 2) : b i ∈ Icc (m - a) (m + a) := by
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    fin_cases i <;> simp [b] <;> constructor <;> linarith
  have hA : A = phase m • (V : Matrix (Fin 2) (Fin 2) ℂ) := by
    change A = phase m • (phase (-m) • A)
    rw [smul_smul, ← phase_add, add_neg_cancel]
    simp
  have hS : A * Aᵀ = (W : Matrix _ _ ℂ) * diagonal (fun i => phase (2 * b i)) *
      star (W : Matrix _ _ ℂ) := by
    rw [hA, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hT, smul_smul, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← diagonal_smul]
    have he : (phase m * phase m) • ![phase t, phase (-t)] = fun i => phase (2 * b i) := by
      funext i
      fin_cases i
      · change (phase m * phase m) * phase t = phase (2 * (m + t / 2))
        rw [← phase_add, ← phase_add]
        congr 1
        ring
      · change (phase m * phase m) * phase (-t) = phase (2 * (m - t / 2))
        rw [← phase_add, ← phase_add]
        congr 1
        ring
    rw [he]
  let d (i : Fin 2) := (2 : ℂ)⁻¹ * (1 + phase (2 * b i))
  have hd (i : Fin 2) : ‖d i‖ = |Real.cos (b i)| := by
    change ‖(2 : ℂ)⁻¹ * (1 + phase (2 * b i))‖ = _
    rw [phase_mean, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  let Wm : Matrix (Fin 2) (Fin 2) ℂ := W
  have hdiag : (2 : ℂ)⁻¹ • (1 + A * Aᵀ) = Wm * diagonal d * star Wm := by
    have hm : Wm * 1 * star Wm = 1 := by
      rw [Matrix.mul_one]
      exact mem_unitaryGroup_iff.mp W.property
    calc
      _ = (2 : ℂ)⁻¹ • (Wm * 1 * star Wm +
          Wm * diagonal (fun i => phase (2 * b i)) * star Wm) := by rw [hm, hS]
      _ = _ := by
        rw [← add_mul, ← mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_one,
          diagonal_add, ← diagonal_smul]
        rfl
  let Abar : unitaryGroup (Fin 2) ℂ := ⟨A.map star, map_star_mem_unitaryGroup_iff.mpr U.property⟩
  have heq : ((A.map Complex.re).toEuclideanLin).singularValues =
      (toEuclideanLin (diagonal d)).singularValues := by
    rw [singularValues_toEuclideanLin_map_ofReal, real_part_eq_of_mul_transpose U]
    change (toEuclideanLin (((2 : ℂ)⁻¹ • (1 + A * Aᵀ)) *
      (Abar : Matrix _ _ ℂ))).singularValues = _
    rw [hdiag, singularValues_toEuclideanLin_mul_unitary]
    change (toEuclideanLin ((W : Matrix _ _ ℂ) * diagonal d *
      (↑(star W) : Matrix _ _ ℂ))).singularValues = _
    rw [singularValues_toEuclideanLin_mul_unitary _ (star W),
      singularValues_toEuclideanLin_unitary_mul _ W]
  let π := Tuple.sortDesc fun i => ‖d i‖
  have hσ (i : Fin 2) : ((A.map Complex.re).toEuclideanLin).singularValues i =
      |Real.cos (b (π i))| := by
    rw [heq, toEuclideanLin_eq_toLin_orthonormal,
      singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℂ) d π
        (Tuple.antitone_sortDesc fun i => ‖d i‖), hd]
  have hfold (i : Fin 2) : Real.arccos |Real.cos (b i)| ≤ b i := by
    calc
      _ ≤ Real.arccos (Real.cos (b i)) := Real.arccos_le_arccos (le_abs_self _)
      _ = _ := Real.arccos_cos (by linarith [(hb i).1]) ((hb i).2.trans hm)
  change (∀ i : Fin 2, Real.arccos (((A.map Complex.re).toEuclideanLin).singularValues i) ≤ m + a) ∧ _
  constructor
  · intro i
    rw [hσ i]
    exact (hfold (π i)).trans (hb (π i)).2
  · change (∑ i : Fin 2, Real.arccos (((A.map Complex.re).toEuclideanLin).singularValues i)) ≤ _
    simp only [hσ]
    calc
      _ ≤ ∑ i : Fin 2, b (π i) := Finset.sum_le_sum fun i _ => hfold (π i)
      _ = 2 * m := by rw [Equiv.sum_comp π b, Fin.sum_univ_two]; simp [b]; ring

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
