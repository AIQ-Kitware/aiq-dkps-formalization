/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.RealFourNegative
public import DavisKahan.FiniteDimensional.DirectRotation.RealificationSingularValues
public import DavisKahan.FiniteDimensional.DirectRotation.RealFourPhaseRectangle
public import TauCeti.LinearAlgebra.Matrix.Realify
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Literal costs in both positive-determinant transport components

Two reciprocal characteristic quadratics give two conjugate unit-circle
pairs. Their displacement cost is computed with full multiplicities and
then applied to both actual positive-component coordinate matrices.
The penalty is arbitrary: regularity and monotonicity enter only in the
subsequent phase-rectangle optimization.
-/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open _root_.Matrix Polynomial

local notation "phase" => (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))

/-- Common planar rotation in the source and complement, written as a
two-by-two complex matrix on the paired principal planes. -/
@[expose] def fourComplexTransport (theta : Fin 2 → ℝ) (gamma : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal (fun i => phase (theta i)) * (TauCeti.Matrix.planeOrthogonal gamma 1).map Complex.ofRealHom

/-- The equal source/complement rotations are the realification of the
two-by-two complex phase matrix. -/
theorem realify_fourComplexTransport (theta : Fin 2 → ℝ) (gamma : ℝ) :
    (fourComplexTransport theta gamma).realify = fourTransport theta gamma gamma 1 1 := by
  rw [fourComplexTransport, Matrix.realify_mul,
    show Complex.ofRealHom = algebraMap ℝ ℂ from rfl, Matrix.realify_map_ofReal, fourTransport]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases hij : i = j <;>
    simp [hij, fourCSRotation, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_sum (h a : ℝ) :
    phase (h+a) + phase (h-a) = 2 * phase h * (Real.cos a : ℂ) := by
  have hs : phase a + phase (-a) = 2 * (Real.cos a : ℂ) := by
    simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [show h-a = h+(-a) by ring, phase_add, phase_add, ← mul_add, hs]
  ring

/-- The characteristic polynomial of the two-by-two attaining matrix has
the phase pair `h+a,h-a` when `cos a = cos d * cos gamma`. -/
theorem charpoly_fourComplexTransport (h d a gamma : ℝ)
    (ha : Real.cos a = Real.cos d * Real.cos gamma) :
    (fourComplexTransport ![h+d, h-d] gamma).charpoly =
      (X - C (phase (h+a))) * (X - C (phase (h-a))) := by
  have htrace : (fourComplexTransport ![h+d, h-d] gamma).trace =
      phase (h+a) + phase (h-a) := by
    rw [phase_sum, ha, Complex.ofReal_mul]
    have hv : (fourComplexTransport ![h+d, h-d] gamma).trace =
        (phase (h+d) + phase (h-d)) * (Real.cos gamma : ℂ) := by
      simp [fourComplexTransport, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
        TauCeti.Matrix.planeOrthogonal, add_mul]
    rw [hv, phase_sum]
    ring
  have hdet : (fourComplexTransport ![h+d, h-d] gamma).det =
      phase (h+a) * phase (h-a) := by
    have hrotation : ((TauCeti.Matrix.planeOrthogonal gamma 1).map Complex.ofRealHom).det = 1 := by
      change (Complex.ofRealHom.mapMatrix (TauCeti.Matrix.planeOrthogonal gamma 1)).det = 1
      rw [← RingHom.map_det, TauCeti.Matrix.det_planeOrthogonal, map_one]
    rw [fourComplexTransport, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
      hrotation, mul_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← phase_add, ← phase_add, show h+d+(h-d) = h+a+(h-a) by ring]
  rw [Matrix.charpoly_fin_two, htrace, hdet, map_add, map_mul]
  ring

private theorem charpoly_realify_complex {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) :
    U.realify.charpoly.map Complex.ofRealHom = U.charpoly * U.charpoly.map (starRingEnd ℂ) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _
    ((Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_)
  rintro _ ⟨x, rfl⟩
  have hscalar : (Matrix.scalar n (x : ℂ)).realify = Matrix.scalar (n ⊕ n) x := by
    have hc : Matrix.scalar n (x : ℂ) = x • (1 : Matrix n n ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hc, Matrix.realify_smul, Matrix.realify_one]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  have heval : U.realify.charpoly.eval x = Complex.normSq (U.charpoly.eval (x : ℂ)) := by
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly, ← hscalar]
    have hsub : (Matrix.scalar n (x : ℂ) - U).realify =
        (Matrix.scalar n (x : ℂ)).realify - U.realify :=
      by simpa only [Matrix.realifyLinearMap_apply] using
        (Matrix.realifyLinearMap n n ℂ).map_sub (Matrix.scalar n (x : ℂ)) U
    rw [← hsub, Matrix.det_realify]
    rfl
  change (U.realify.charpoly.map Complex.ofRealHom).eval (x : ℂ) =
    (U.charpoly * U.charpoly.map (starRingEnd ℂ)).eval (x : ℂ)
  rw [show (U.realify.charpoly.map Complex.ofRealHom).eval (x : ℂ) =
      ((U.realify.charpoly.eval x : ℝ) : ℂ) from Polynomial.eval_map_apply Complex.ofRealHom x,
    heval, Polynomial.eval_mul]
  have hconj : (U.charpoly.map (starRingEnd ℂ)).eval (x : ℂ) =
      (starRingEnd ℂ) (U.charpoly.eval (x : ℂ)) := by
    simpa only [Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (starRingEnd ℂ) (x : ℂ) (p := U.charpoly))
  rw [hconj]
  exact (Complex.mul_conj _).symm

private theorem phase_displacement_norm (t : ℝ) :
    ‖1 - phase t‖ = Real.sqrt (2 - 2 * Real.cos t) := by
  change ‖1 - Complex.exp ((t : ℂ) * Complex.I)‖ = _
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_add, add_zero, mul_one, sub_zero]
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The two-by-two complex spectrum computes the cost of the realified
attaining matrix, with each displacement chord repeated twice. -/
theorem fourTransport_equal_rotations_cost_via_charpoly (h d a gamma : ℝ)
    (ha : Real.cos a = Real.cos d * Real.cos gamma) (rho : ℝ → ℝ) :
    fourDisplacementCost rho (fourTransport ![h+d, h-d] gamma gamma 1 1) =
      2*rho (Real.sqrt (2-2*Real.cos (h+a))) + 2*rho (Real.sqrt (2-2*Real.cos (h-a))) := by
  let W := fourTransport ![h+d, h-d] gamma gamma 1 1
  have hW : W.transpose * W = 1 :=
    (fourTransport_mem_fiber ![h+d, h-d] gamma gamma 1 1 (by norm_num) (by norm_num)).1
  let mu : Fin 4 → ℂ := ![phase (h+a), phase (h-a),
    (starRingEnd ℂ) (phase (h+a)), (starRingEnd ℂ) (phase (h-a))]
  have hpoly : W.charpoly.map Complex.ofRealHom = ∏ i : Fin 4, (X - C (mu i)) := by
    rw [show W = (fourComplexTransport ![h+d,h-d] gamma).realify from
      (realify_fourComplexTransport _ _).symm, charpoly_realify_complex,
      charpoly_fourComplexTransport h d a gamma ha]
    simp [Fin.prod_univ_four, mu]
    ring
  have hnorm (t : ℝ) :
      ‖1 - (starRingEnd ℂ) (phase t)‖ = Real.sqrt (2-2*Real.cos t) := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, phase_displacement_norm]
  unfold fourDisplacementCost
  change (∑ i : Fin (Fintype.card (Fin 2 ⊕ Fin 2)),
    rho ((LinearMap.id - W.toEuclideanLin).singularValues i)) = _
  rw [Matrix.sum_displacement_singularValues_eq_complex_roots_of_orthogonal W hW, hpoly,
    Polynomial.roots_prod _ _ (by
      simp only [Finset.prod_ne_zero_iff]
      exact fun i _ => Polynomial.X_sub_C_ne_zero (mu i))]
  norm_num [mu]
  have hleft := phase_displacement_norm (h+a)
  have hright := phase_displacement_norm (h-a)
  have hcLeft := hnorm (h+a)
  have hcRight := hnorm (h-a)
  simp only [Complex.ofReal_add, Complex.ofReal_sub] at hleft hright hcLeft hcRight
  rw [hleft, hright, hcLeft, hcRight]
  ring

/-- Compute the attaining cost from the complex two-by-two spectrum and
the doubling of singular values under realification. -/
theorem fourTransport_equal_rotations_cost (h d a gamma : ℝ)
    (ha : Real.cos a = Real.cos d * Real.cos gamma) (rho : ℝ → ℝ) :
    fourDisplacementCost rho (fourTransport ![h+d, h-d] gamma gamma 1 1) =
      2*rho (Real.sqrt (2-2*Real.cos (h+a))) + 2*rho (Real.sqrt (2-2*Real.cos (h-a))) := by
  let A := fourComplexTransport ![h+d, h-d] gamma
  have hAr : A.realify = fourTransport ![h+d, h-d] gamma gamma 1 1 :=
    realify_fourComplexTransport _ _
  have hA : A ∈ unitaryGroup (Fin 2) ℂ := by
    apply realify_mem_orthogonalGroup_iff.mp
    rw [mem_orthogonalGroup_iff', hAr]
    exact (fourTransport_mem_fiber ![h+d, h-d] gamma gamma 1 1 (by norm_num) (by norm_num)).1
  let U : unitaryGroup (Fin 2) ℂ := ⟨A, hA⟩
  rw [← hAr]
  unfold fourDisplacementCost
  change (∑ i : Fin (Fintype.card (Fin 2 ⊕ Fin 2)),
    rho ((LinearMap.id - A.realify.toEuclideanLin).singularValues i)) = _
  rw [sum_displacement_singularValues_realify_unitary U rho]
  change (A.charpoly.roots.map (fun z => rho ‖1 - z‖)).sum +
    (A.charpoly.roots.map (fun z => rho ‖1 - z‖)).sum = _
  rw [show A.charpoly = _ from charpoly_fourComplexTransport h d a gamma ha,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))]
  simp only [roots_X_sub_C, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_singleton, phase_displacement_norm]
  ring

/-- Two reciprocal quadratic factors compute the literal real orthogonal
cost, without a separated-root or nonzero-displacement assumption. -/
theorem four_displacement_cost_of_reciprocal_quadratics
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.transpose * A = 1)
    (T S : ℝ) (hT : T ∈ Set.Icc (-2) 2) (hS : S ∈ Set.Icc (-2) 2)
    (hpoly : A.charpoly = (X ^ 2 - C T * X + 1) * (X ^ 2 - C S * X + 1))
    (rho : ℝ → ℝ) :
    (∑ i : Fin (Fintype.card n), rho ((LinearMap.id - A.toEuclideanLin).singularValues i)) =
      2 * rho (Real.sqrt (2 - T)) + 2 * rho (Real.sqrt (2 - S)) := by
  obtain ⟨w, hwadd, hwmul, hw⟩ := TauCeti.exists_unit_circle_pair_of_trace_mem T hT
  obtain ⟨v, hvadd, hvmul, hv⟩ := TauCeti.exists_unit_circle_pair_of_trace_mem S hS
  have hquad (z : ℝ) (a : ℂ) (ha : a + star a = (z : ℂ)) (hm : a * star a = 1) :
      (X - C a) * (X - C (star a)) = X ^ 2 - C (z : ℂ) * X + 1 := by
    calc
      _ = X ^ 2 - C (a + star a) * X + C (a * star a) := by
        simp only [map_add, map_mul]; ring
      _ = _ := by rw [ha, hm, map_one]
  have hwstar : ‖1 - (starRingEnd ℂ) w‖ = Real.sqrt (2 - T) := by
    change ‖1 - star w‖ = _
    rw [← star_one (R := ℂ), ← star_sub, norm_star, hw]
  have hvstar : ‖1 - (starRingEnd ℂ) v‖ = Real.sqrt (2 - S) := by
    change ‖1 - star v‖ = _
    rw [← star_one (R := ℂ), ← star_sub, norm_star, hv]
  let mu : Fin 4 → ℂ := ![w, star w, v, star v]
  have hfactor : A.charpoly.map Complex.ofRealHom = ∏ i : Fin 4, (X - C (mu i)) := by
    rw [hpoly]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, Fin.prod_univ_four]
    change (X ^ 2 - C (T : ℂ) * X + 1) * (X ^ 2 - C (S : ℂ) * X + 1) =
      (X - C w) * (X - C (star w)) * (X - C v) * (X - C (star v))
    rw [← hquad T w hwadd hwmul, ← hquad S v hvadd hvmul]
    ring
  rw [Matrix.sum_displacement_singularValues_eq_complex_roots_of_orthogonal A hA rho,
    hfactor, Polynomial.roots_prod _ _ (by
      simp only [Finset.prod_ne_zero_iff]
      exact fun i _ => Polynomial.X_sub_C_ne_zero (mu i))]
  simp [mu, hw, hv, hwstar, hvstar]
  ring

/-- The two phase cosines in a positive-component quartic determine its
actual displacement cost. No bounds on `x,y` or penalty are needed. -/
theorem four_displacement_cost_of_positive_quartic
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.transpose * A = 1) (x y : ℝ)
    (hpoly : A.charpoly = X ^ 4 - C (4*Real.cos x*Real.cos y)*X ^ 3 +
      C (4*Real.cos x^2+4*Real.cos y^2-2)*X ^ 2 -
      C (4*Real.cos x*Real.cos y)*X + 1) (rho : ℝ → ℝ) :
    (∑ i : Fin (Fintype.card n), rho ((LinearMap.id - A.toEuclideanLin).singularValues i)) =
      2*rho (Real.sqrt (2-2*Real.cos (x+y))) +
        2*rho (Real.sqrt (2-2*Real.cos (x-y))) := by
  rw [positive_four_quartic_eq_phase_quadratics x y] at hpoly
  exact four_displacement_cost_of_reciprocal_quadratics A hA _ _
    ⟨by linarith [Real.neg_one_le_cos (x+y)], by linarith [Real.cos_le_one (x+y)]⟩
    ⟨by linarith [Real.neg_one_le_cos (x-y)], by linarith [Real.cos_le_one (x-y)]⟩ hpoly rho

/-- Exact literal cost in the full rotation--rotation component, expressed
using any two angles with the prescribed phase cosines. -/
theorem fourTransport_rotations_cost_of_phase_cosines
    (h d r s x y : ℝ)
    (hx : Real.cos x = Real.cos h*Real.cos s)
    (hy : Real.cos y = Real.cos d*Real.cos r) (rho : ℝ → ℝ) :
    fourDisplacementCost rho (fourTransport ![h+d, h-d] (r+s) (r-s) 1 1) =
      2*rho (Real.sqrt (2-2*Real.cos (x+y))) +
        2*rho (Real.sqrt (2-2*Real.cos (x-y))) := by
  have hpoly : (fourTransport ![h+d, h-d] (r+s) (r-s) 1 1).charpoly =
      X ^ 4 - C (4*Real.cos x*Real.cos y)*X ^ 3 +
      C (4*Real.cos x^2+4*Real.cos y^2-2)*X ^ 2 -
      C (4*Real.cos x*Real.cos y)*X + 1 := by
    rw [charpoly_fourTransport, charpoly_fourTransportMatrix_rotations, hx, hy]
  have hcost := four_displacement_cost_of_positive_quartic _
    (fourTransport_mem_fiber ![h+d, h-d] (r+s) (r-s) 1 1 (by norm_num) (by norm_num)).1
    x y hpoly rho
  rw [Fintype.card_sum, Fintype.card_fin] at hcost
  exact hcost

/-- Exact literal cost in the full two-reflection positive component.
It retains all competitors in that component, rather than prescribing
independent principal-plane transport. -/
theorem fourTransport_reflections_cost_of_phase_cosines
    (h d r s x y : ℝ)
    (hx : Real.cos x = Real.sin h*Real.cos s)
    (hy : Real.cos y = -Real.sin d*Real.cos r) (rho : ℝ → ℝ) :
    fourDisplacementCost rho (fourTransport ![h+d, h-d] (r+s) (r-s) (-1) (-1)) =
      2*rho (Real.sqrt (2-2*Real.cos (x+y))) +
        2*rho (Real.sqrt (2-2*Real.cos (x-y))) := by
  have hpoly : (fourTransport ![h+d, h-d] (r+s) (r-s) (-1) (-1)).charpoly =
      X ^ 4 - C (4*Real.cos x*Real.cos y)*X ^ 3 +
      C (4*Real.cos x^2+4*Real.cos y^2-2)*X ^ 2 -
      C (4*Real.cos x*Real.cos y)*X + 1 := by
    rw [charpoly_fourTransport, charpoly_fourTransportMatrix_reflections, hx, hy]
  have hcost := four_displacement_cost_of_positive_quartic _
    (fourTransport_mem_fiber ![h+d, h-d] (r+s) (r-s) (-1) (-1) (by norm_num) (by norm_num)).1
    x y hpoly rho
  rw [Fintype.card_sum, Fintype.card_fin] at hcost
  exact hcost

/-- Every rotation--rotation competitor has actual principal phase
coordinates in the full rectangle, with its literal cost retained. -/
theorem exists_fourTransport_rotations_phase_rectangle
    (h d r s : ℝ) (hd : 0 ≤ d) (hdh : d ≤ h) (hh : h ≤ Real.pi / 2)
    (rho : ℝ → ℝ) :
    ∃ x ∈ Set.Icc h (Real.pi-h), ∃ y ∈ Set.Icc d (Real.pi-d),
      Real.cos x = Real.cos h*Real.cos s ∧
      Real.cos y = Real.cos d*Real.cos r ∧
      fourDisplacementCost rho (fourTransport ![h+d, h-d] (r+s) (r-s) 1 1) =
        2*rho (Real.sqrt (2-2*Real.cos (x+y))) +
          2*rho (Real.sqrt (2-2*Real.cos (x-y))) := by
  obtain ⟨hx, hxmem⟩ := arccos_cos_mul_cos_data h s ⟨hd.trans hdh, hh⟩
  obtain ⟨hy, hymem⟩ := arccos_cos_mul_cos_data d r ⟨hd, hdh.trans hh⟩
  exact ⟨_, hxmem, _, hymem, hx, hy,
    fourTransport_rotations_cost_of_phase_cosines h d r s _ _ hx hy rho⟩

/-- After exchanging the two phase coordinates, every two-reflection
competitor lies in the rotation rectangle and has the same literal cost.
The containment uses the larger principal-angle bound `h+d <= pi/2`. -/
theorem exists_fourTransport_reflections_phase_rectangle
    (h d r s : ℝ) (hd : 0 ≤ d) (hdh : d ≤ h) (hhd : h+d ≤ Real.pi / 2)
    (rho : ℝ → ℝ) :
    ∃ x ∈ Set.Icc h (Real.pi-h), ∃ y ∈ Set.Icc d (Real.pi-d),
      Real.cos x = -Real.sin d*Real.cos r ∧
      Real.cos y = Real.sin h*Real.cos s ∧
      fourDisplacementCost rho (fourTransport ![h+d, h-d] (r+s) (r-s) (-1) (-1)) =
        2*rho (Real.sqrt (2-2*Real.cos (x+y))) +
          2*rho (Real.sqrt (2-2*Real.cos (x-y))) := by
  obtain ⟨hy, hymem⟩ := arccos_cos_mul_cos_data (Real.pi/2-h) s
    ⟨by linarith, by linarith⟩
  obtain ⟨hx, hxmem⟩ := arccos_cos_mul_cos_data (Real.pi/2-d) (r+Real.pi)
    ⟨by linarith, by linarith⟩
  let x := Real.arccos (Real.cos (Real.pi/2-d)*Real.cos (r+Real.pi))
  let y := Real.arccos (Real.cos (Real.pi/2-h)*Real.cos s)
  have hxcos : Real.cos x = -Real.sin d*Real.cos r := by
    simpa only [x, Real.cos_pi_div_two_sub, Real.cos_add_pi, mul_neg, neg_mul] using hx
  have hycos : Real.cos y = Real.sin h*Real.cos s := by
    simpa only [y, Real.cos_pi_div_two_sub] using hy
  refine ⟨x, ⟨by linarith [hxmem.1], by linarith [hxmem.2]⟩,
    y, ⟨by linarith [hymem.1], by linarith [hymem.2]⟩, hxcos, hycos, ?_⟩
  have hcost := fourTransport_reflections_cost_of_phase_cosines h d r s y x hycos hxcos rho
  have hdiff : Real.cos (y-x) = Real.cos (x-y) := by
    rw [← Real.cos_neg (x-y), neg_sub]
  simpa only [add_comm y x, hdiff] using hcost

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
