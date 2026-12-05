/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import ForTauCeti.Analysis.InnerProductSpace.Complexification.SourceCoordinates
public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealComplexPairCost

/-! # The paired cost in real source coordinates -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open TauCeti.RealComplexification SchattenPhaseTransition
open scoped ENNReal InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [CompleteSpace H]

local macro "phase " t:term:max : term => `(Complex.exp ((($t : ℝ) : ℂ) * Complex.I))

omit [CompleteSpace H] in
private theorem finrank_of_source_coordinates (F : Submodule ℝ H)
    (e : RealComplexification F ≃ₗᵢ[ℝ] H) :
    Module.finrank ℝ H = 2 * Module.finrank ℝ F := by
  rw [← e.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank ℝ ℂ (RealComplexification F),
    Complex.finrank_real_complex, finrank_complex]

/-- A complex structure exchanging the source and its complement gives
equal source and complement ranks. -/
theorem finrank_eq_two_mul_of_complexStructure
    (F : Submodule ℝ H) (J : H →L[ℝ] H) (hJstar : star J = -J) (hJsq : J * J = -1)
    (hPJ : F.starProjection * J = J * (1 - F.starProjection)) :
    Module.finrank ℝ H = 2 * Module.finrank ℝ F := by
  obtain ⟨e, _, _⟩ := exists_complexification_isometry_of_source F J hJstar hJsq hPJ
  exact finrank_of_source_coordinates F e

private theorem exists_complex_coordinates_of_real_two_phase_model
    (F : Submodule ℝ H) (V : H ≃ₗᵢ[ℝ] H) (hHdim : Module.finrank ℝ H = 4)
    (J Q : H →L[ℝ] H) (hJstar : star J = -J) (hJsq : J * J = -1)
    (hPJ : F.starProjection * J = J * (1 - F.starProjection))
    (hVJ : Commute (V : H →L[ℝ] H) J) (hQJ : Commute Q J) (hQQ : Q * Q = Q)
    (a b : ℝ) (ha : a ∈ Set.Ioo 0 Real.pi) (hb : b ∈ Set.Ioo 0 Real.pi)
    (hmodel : ∀ x, V x = Real.cos a • x + Real.sin a • J x +
          ((Real.cos b - Real.cos a) • Q x + (Real.sin b - Real.sin a) • J (Q x))) :
    ∃ (T : RealComplexification F ≃ₗᵢ[ℂ] RealComplexification F)
      (e : RealComplexification F → H) (c : OrthonormalBasis (Fin 2) ℂ (RealComplexification F)),
      Module.finrank ℝ F = 2 ∧
      (∀ x y, ⟪e x, e y⟫_ℝ = (⟪x, y⟫_ℂ).re) ∧
      (∀ z, V (e z) = e (T z)) ∧ (∀ i, e (c i) ∈ F) ∧
      ∀ x t, x ≠ 0 → |t| ≤ Real.pi → T x = phase t • x → t ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨e, he, heI⟩ := exists_complexification_isometry_of_source F J hJstar hJsq hPJ
  have hrank := finrank_of_source_coordinates F e
  have hFdim : Module.finrank ℝ F = 2 := by omega
  let u := (stdOrthonormalBasis ℝ F).reindex (finCongr hFdim)
  obtain ⟨c, hc⟩ := exists_orthonormalBasis_ofReal u
  obtain ⟨Q₀, hQ₀⟩ := exists_complex_map_in_source_coordinates F J e heI Q.toLinearMap
    (fun x => congrArg (fun A : H →L[ℝ] H => A x) hQJ.eq)
  obtain ⟨T₀, hT₀⟩ := exists_complex_map_in_source_coordinates F J e heI V.toLinearMap
    (fun x => congrArg (fun A : H →L[ℝ] H => A x) hVJ.eq)
  let T₁ : RealComplexification F →ₗᵢ[ℂ] RealComplexification F :=
    { toLinearMap := T₀
      norm_map' := fun z => by
        rw [← e.norm_map (T₀ z), hT₀]
        exact (V.norm_map _).trans (e.norm_map _) }
  let T := LinearIsometryEquiv.ofSurjective T₁
    (LinearMap.injective_iff_surjective.mp T₁.injective)
  have hVe (z : RealComplexification F) : V (e z) = e (T z) := (hT₀ z).symm
  have hQidem (z : RealComplexification F) : Q₀ (Q₀ z) = Q₀ z := by
    apply e.injective
    rw [hQ₀, hQ₀]
    exact congrArg (fun A : H →L[ℝ] H => A (e z)) hQQ
  have hEuler (t : ℝ) : phase t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hTmodel (z : RealComplexification F) :
      T z = phase a • z + (phase b - phase a) • Q₀ z := by
    have hrotate (t : ℝ) (w : RealComplexification F) :
        e (phase t • w) = Real.cos t • e w + Real.sin t • J (e w) := by
      rw [hEuler, add_smul, mul_smul, coe_real_smul (Real.cos t) w,
        coe_real_smul (Real.sin t) (Complex.I • w), map_add, e.map_smul, e.map_smul, heI]
    apply e.injective
    rw [← hVe, hmodel, show (phase b - phase a) • Q₀ z =
      phase b • Q₀ z - phase a • Q₀ z from sub_smul _ _ _, map_add, map_sub,
      hrotate, hrotate, hrotate, hQ₀]
    module
  have hsource (i : Fin 2) : e (c i) ∈ F := by
    rw [hc, he, re_ofReal, im_ofReal, Submodule.coe_zero, map_zero, add_zero]
    exact (u i).property
  have heinner (x y : RealComplexification F) : ⟪e x, e y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
    have hreal := norm_add_sq_real (e x) (e y)
    have hcomplex := norm_add_sq (𝕜 := ℂ) x y
    rw [← e.map_add, e.norm_map, e.norm_map, e.norm_map] at hreal
    change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hcomplex
    linarith
  have hph (x : RealComplexification F) (t : ℝ) (hx : x ≠ 0) (ht : |t| ≤ Real.pi)
      (hTx : T x = phase t • x) : t ∈ Set.Ioo 0 Real.pi := by
    have hs : phase t = phase a ∨ phase t = phase b := by
      by_cases hta : phase t = phase a
      · exact Or.inl hta
      · right
        have heq : (phase t - phase a) • x = (phase b - phase a) • Q₀ x := by
          have hv := hTmodel x
          rw [hTx] at hv
          linear_combination (norm := module) hv
        have hQx : Q₀ x = x := by
          have h := congrArg Q₀ heq
          rw [map_smul, map_smul, hQidem, ← heq] at h
          exact smul_right_injective (RealComplexification F) (sub_ne_zero.mpr hta) h
        apply smul_left_injective ℂ hx
        change phase t • x = phase b • x
        rw [← hTx, hTmodel, hQx, ← add_smul]
        congr 1
        ring
    have hsin : 0 < Real.sin t := by
      rcases hs with hs | hs
      · have hh := congrArg Complex.im hs
        simp only [Complex.exp_ofReal_mul_I_im] at hh
        rw [hh]
        exact Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
      · have hh := congrArg Complex.im hs
        simp only [Complex.exp_ofReal_mul_I_im] at hh
        rw [hh]
        exact Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
    refine ⟨?_, ?_⟩
    · by_contra h
      exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_gt h) (abs_le.mp ht).1).not_gt hsin
    · exact lt_of_le_of_ne (abs_le.mp ht).2 (fun h => by simp [h] at hsin)
  exact ⟨T, e, c, hFdim, heinner, hVe, hsource, hph⟩

/-- The Schatten paired lower bound for the two-phase real restriction. -/
theorem schatten_edge_bound_of_real_two_phase_model
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (F : Submodule ℝ H) (V : H ≃ₗᵢ[ℝ] H) (hHdim : Module.finrank ℝ H = 4)
    (J Q : H →L[ℝ] H) (hJstar : star J = -J) (hJsq : J * J = -1)
    (hPJ : F.starProjection * J = J * (1 - F.starProjection))
    (hVJ : Commute (V : H →L[ℝ] H) J) (hQJ : Commute Q J) (hQQ : Q * Q = Q)
    (a b : ℝ) (ha : a ∈ Set.Ioo 0 Real.pi) (hb : b ∈ Set.Ioo 0 Real.pi)
    (hmodel : ∀ x, V x = Real.cos a • x + Real.sin a • J x +
          ((Real.cos b - Real.cos a) • Q x + (Real.sin b - Real.sin a) • J (Q x))) :
    let B := F.map V.toLinearMap
    let h := (F.principalAngles B 0 + F.principalAngles B 1) / 2
    let d := (F.principalAngles B 0 - F.principalAngles B 1) / 2
    2 * phasePower p.toReal h (max d (optimalPhase p.toReal h)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ H H p
          (LinearMap.id - V.toLinearMap) ^ p.toReal := by
  obtain ⟨T, e, c, hFdim, heinner, hVe, hsource, hph⟩ :=
    exists_complex_coordinates_of_real_two_phase_model F V hHdim J Q hJstar hJsq hPJ
      hVJ hQJ hQQ a b ha hb hmodel
  exact schatten_edge_bound_of_complex_coordinates p hp hp1 hp2 F hFdim hHdim
    V T e heinner hVe c hsource hph

/-- On a real stationary pair, the real source and its imaginary copy
provide the coordinates for the same-sign complex phase lower bound. -/
theorem det_and_schatten_edge_bound_of_real_two_phase_model
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (F : Submodule ℝ H) (V : H ≃ₗᵢ[ℝ] H) (hHdim : Module.finrank ℝ H = 4)
    (J Q : H →L[ℝ] H) (hJstar : star J = -J) (hJsq : J * J = -1)
    (hPJ : F.starProjection * J = J * (1 - F.starProjection))
    (hVJ : Commute (V : H →L[ℝ] H) J) (hQJ : Commute Q J) (hQQ : Q * Q = Q)
    (a b : ℝ) (ha : a ∈ Set.Ioo 0 Real.pi) (hb : b ∈ Set.Ioo 0 Real.pi)
    (hmodel : ∀ x, V x = Real.cos a • x + Real.sin a • J x +
          ((Real.cos b - Real.cos a) • Q x + (Real.sin b - Real.sin a) • J (Q x))) :
    let B := F.map V.toLinearMap
    let h := (F.principalAngles B 0 + F.principalAngles B 1) / 2
    let d := (F.principalAngles B 0 - F.principalAngles B 1) / 2
    LinearMap.det V.toLinearMap = 1 ∧
      2 * phasePower p.toReal h (max d (optimalPhase p.toReal h)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ H H p
          (LinearMap.id - V.toLinearMap) ^ p.toReal := by
  obtain ⟨T, e, c, hFdim, heinner, hVe, hsource, hph⟩ :=
    exists_complex_coordinates_of_real_two_phase_model F V hHdim J Q hJstar hJsq hPJ
      hVJ hQJ hQQ a b ha hb hmodel
  exact det_and_schatten_edge_bound_of_complex_coordinates p hp hp1 hp2 F hFdim hHdim
    V T e heinner hVe c hsource hph

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
