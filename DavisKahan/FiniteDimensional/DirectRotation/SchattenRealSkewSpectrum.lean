/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealSkewGradient
public import DavisKahan.FiniteDimensional.DirectRotation.SchattenGradientSpectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Rotation phases on real squared-gradient eigenspaces -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.SchattenPhaseTransition

open Set TauCeti.RealComplexification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "𝓔" => RealComplexification E
local macro "phase " t:term:max : term => `(Complex.exp ((($t : ℝ) : ℂ) * Complex.I))
local macro "grad " p:term:max t:term:max : term => `(schattenPhaseDerivative $p (phase $t))

/-- On a positive squared-gradient level, the absolute principal phase is
one of the two positive scalar roots. The roots may coincide. -/
theorem exists_phases_of_squared_gradient_level (p g : ℝ)
    (hp1 : 1 < p) (hp2 : p < 2) (hg : 0 < g) :
    ∃ a ∈ Ioo 0 Real.pi, ∃ b ∈ Ioo 0 Real.pi, a ≤ b ∧
      ∀ t, |t| ≤ Real.pi → grad p t ^ 2 = g ^ 2 →
        grad p (|t|) = g ∧ (|t| = a ∨ |t| = b) := by
  have habs (t : ℝ) (ht : |t| ≤ Real.pi) (he : grad p t ^ 2 = g ^ 2) :
      grad p (|t|) = g := by
    have h0 : 0 ≤ grad p (|t|) := by
      rw [schattenPhaseDerivative_exp]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
        (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) ht)
    apply (sq_eq_sq₀ h0 hg.le).mp
    rcases le_or_gt 0 t with h | h
    · simpa only [abs_of_nonneg h] using he
    · rw [abs_of_neg h, schattenPhaseDerivative_exp_neg, neg_sq, he]
  have hc := criticalAngle_mem p hp1 hp2
  have hcrit : criticalAngle p ∈ Ioo 0 Real.pi := ⟨hc.1, by linarith [hc.2, Real.pi_pos]⟩
  let m := p * phaseAmplitude p (criticalAngle p)
  rcases lt_trichotomy g m with hl | he | hh
  · obtain ⟨a, ha, b, hb, h⟩ := schattenPhaseDerivative_level_set p g hp1 hp2 hg hl
    refine ⟨a, ⟨ha.1, ha.2.trans hcrit.2⟩, b, ⟨hcrit.1.trans hb.1, hb.2⟩,
      (ha.2.trans hb.1).le, ?_⟩
    intro t ht ht2
    have hval := habs t ht ht2
    exact ⟨hval, (h _ (by simpa only [abs_abs] using ht)).mp hval⟩
  · refine ⟨criticalAngle p, hcrit, criticalAngle p, hcrit, le_rfl, ?_⟩
    intro t ht ht2
    have hval := habs t ht ht2
    exact ⟨hval, Or.inl ((schattenPhaseDerivative_max_level_set p |t| hp1 hp2
      (by simpa only [abs_abs] using ht)).mp (hval.trans he))⟩
  · refine ⟨criticalAngle p, hcrit, criticalAngle p, hcrit, le_rfl, ?_⟩
    intro t ht ht2
    have hval := habs t ht ht2
    have htpos := principal_phase_pos_of_schattenPhaseDerivative_pos p |t|
      (by linarith) (by simpa only [abs_abs] using ht) (hval ▸ hg)
    have hle := mul_le_mul_of_nonneg_left (phaseAmplitude_le_criticalAngle p |t| hp1 hp2
      ⟨htpos.1.le, htpos.2.le⟩) (show 0 ≤ p by linarith)
    rw [← schattenPhaseDerivative_exp_eq_amplitude p |t| htpos, hval] at hle
    exact (hh.not_ge hle).elim

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem apply_eq_on_spectral_level {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ 𝓔) (D L R : 𝓔 →L[ℂ] 𝓔) (d : ι → ℂ)
    (hD : ∀ i, D (b i) = d i • b i) (g : ℂ)
    (h : ∀ i, d i = g → L (b i) = R (b i))
    (x : 𝓔) (hx : D x = g • x) : L x = R x := by
  classical
  have hd (i : ι) : b.repr x i = 0 ∨ d i = g := by
    have hcoeff := congrArg (fun z : 𝓔 => b.repr z i) hx
    conv_lhs at hcoeff =>
      rw [← b.sum_repr x, map_sum, map_sum, Finset.sum_apply']
    simp only [map_smul, hD, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)] at hcoeff
    exact (mul_eq_zero.mp (show b.repr x i * (d i - g) = 0 by
      rw [mul_sub, hcoeff, mul_comm g, sub_self])).imp_right sub_eq_zero.mp
  calc
    L x = ∑ i, b.repr x i • L (b i) := by simp only [← map_smul, ← map_sum, b.sum_repr]
    _ = ∑ i, b.repr x i • R (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hd i with hi | hi
      · simp only [hi, zero_smul]
      · rw [h i hi]
    _ = R x := by simp only [← map_smul, ← map_sum, b.sum_repr]

private theorem exists_unitary_squared_gradient_basis (p : ℝ) (U : unitary (𝓔 →L[ℂ] 𝓔)) :
    let G := schattenUnitaryGradient p (U : 𝓔 →L[ℂ] 𝓔)
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ 𝓔)) ℂ 𝓔, ∃ t : Fin (Module.finrank ℂ 𝓔) → ℝ,
      ∀ i, |t i| ≤ Real.pi ∧
        (U : 𝓔 →L[ℂ] 𝓔) (b i) = phase (t i) • b i ∧
        star (U : 𝓔 →L[ℂ] 𝓔) (b i) = phase (-t i) • b i ∧
        G (b i) = (grad p (t i) : ℂ) • b i ∧
        (G * G) (b i) = ((grad p (t i)) ^ 2 : ℝ) • b i := by
  let U₀ := (U : 𝓔 →L[ℂ] 𝓔)
  let G := schattenUnitaryGradient p U₀
  let := ContinuousLinearMap.isStarNormal_toLinearMap U₀
  obtain ⟨b, z, hz⟩ := LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
      U₀.toLinearMap (ι := Fin (Module.finrank ℂ 𝓔)) (by simp)
  let t i := (z i).arg
  have hphase (i) : phase (t i) = z i := by
    have hnorm : ‖z i‖ = 1 := by
      have h := ContinuousLinearMap.norm_map_of_mem_unitary U.property (b i)
      change ‖U₀.toLinearMap (b i)‖ = _ at h
      rwa [hz, norm_smul, b.norm_eq_one, mul_one] at h
    simpa only [hnorm, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (z i)
  refine ⟨b, t, fun i => ?_⟩
  have hUi : U₀ (b i) = phase (t i) • b i := (hz i).trans (by rw [hphase])
  have hstar : star U₀ (b i) = phase (-t i) • b i := by
    rw [← cfc_star_id (R := ℂ) (a := U₀)]
    convert ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_isStarNormal _ hUi using 2
    change phase (-t i) = (starRingEnd ℂ) (phase (t i))
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.ofReal_neg, neg_mul, mul_neg]
  have hG := schattenUnitaryGradient_apply_of_apply_eq_smul p U₀ (b i) _ hUi
  refine ⟨Complex.abs_arg_le_pi _, hUi, hstar, hG, ?_⟩
  change G (G (b i)) = _
  change G (b i) = _ at hG
  rw [hG, map_smul, hG, smul_smul, ← Complex.ofReal_mul, RCLike.real_smul_eq_coe_smul (K := ℂ), sq]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem complexify_skew_square (p : ℝ) (W : E →L[ℝ] E)
    (A : E →L[ℝ] E) (hA : complexify A = Complex.I • schattenUnitaryGradient p (complexify W)) :
    complexify (-(A * A)) =
      schattenUnitaryGradient p (complexify W) * schattenUnitaryGradient p (complexify W) := by
  let f := complexifyStarAlgHom (E := E)
  change f (-(A * A)) = _
  rw [map_neg, map_mul]
  change -(complexify A * complexify A) = _
  rw [hA, smul_mul_assoc, ← mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, mul_neg, neg_neg]

/-- The transporter is symmetric on the real zero squared-gradient level. -/
theorem real_unitary_eq_adjoint_on_zero_gradient_level
    (p : ℝ) (hp : 0 < p) (W : unitary (E →L[ℝ] E)) (A : E →L[ℝ] E)
    (hA : complexify A = Complex.I • schattenUnitaryGradient p (complexify (W : E →L[ℝ] E)))
    (x : E) (hx : (-(A * A)) x = 0) :
    (W : E →L[ℝ] E) x = star (W : E →L[ℝ] E) x := by
  let U : unitary (𝓔 →L[ℂ] 𝓔) :=
    ⟨complexify (W : E →L[ℝ] E), (mem_unitary_complexify_iff _).mpr W.property⟩
  let G := schattenUnitaryGradient p (U : 𝓔 →L[ℂ] 𝓔)
  obtain ⟨b, t, h⟩ := exists_unitary_squared_gradient_basis p U
  have hc : (G * G) (ofReal x) = (0 : ℂ) • ofReal x := by
    rw [← complexify_skew_square p (W : E →L[ℝ] E) A hA, complexify_ofReal, hx, map_zero, zero_smul]
  have he := apply_eq_on_spectral_level b.toBasis (G * G) U
    (star (U : 𝓔 →L[ℂ] 𝓔)) (fun i => ((grad p (t i)) ^ 2 : ℝ))
    (fun i => by simpa only [b.coe_toBasis, ← coe_real_smul] using
      (h i).2.2.2.2) 0 (fun i hi => ?_) (ofReal x) hc
  · apply ofReal.injective
    have hstar : star (U : 𝓔 →L[ℂ] 𝓔) = complexify (star (W : E →L[ℝ] E)) :=
      (map_star (complexifyStarAlgHom (E := E)) _).symm
    simpa only [U, hstar, complexify_ofReal] using he
  · have hd : grad p (t i) = 0 := by
      have hr : grad p (t i) ^ 2 = 0 := by exact_mod_cast hi
      exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hr
    have hz := (schattenPhaseDerivative_eq_zero_iff_of_norm_eq_one p hp _
      (Complex.norm_exp_ofReal_mul_I _)).mp hd
    change (U : 𝓔 →L[ℂ] 𝓔) (b i) = star (U : 𝓔 →L[ℂ] 𝓔) (b i)
    rw [(h i).2.1]
    have hh : star (U : 𝓔 →L[ℂ] 𝓔) (b i) = (starRingEnd ℂ) (phase (t i)) • b i := by
      let := isStarNormal_of_mem_unitary U.property
      rw [← cfc_star_id (R := ℂ) (a := (U : 𝓔 →L[ℂ] 𝓔))]
      exact ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_isStarNormal _ (h i).2.1
    rw [hh]
    rcases hz with he | he <;> rw [he] <;> simp

private theorem rotation_phase_identity (p g t : ℝ) (hg : 0 < g)
    (ht : grad p (|t|) = g) :
    phase t = (Real.cos |t| : ℂ) + (Real.sin |t| : ℂ) * (Complex.I * (grad p t / g : ℝ)) := by
  have hpos : 0 ≤ t → grad p t / g = 1 := fun h =>
    div_eq_one_iff_eq (ne_of_gt hg) |>.mpr ((abs_of_nonneg h) ▸ ht)
  have hneg : t < 0 → grad p t / g = -1 := by
    intro h
    rw [abs_of_neg h, schattenPhaseDerivative_exp_neg] at ht
    rw [neg_eq_iff_eq_neg.mp ht, neg_div, div_self (ne_of_gt hg)]
  change Complex.exp (↑t * Complex.I) = _
  rcases le_or_gt 0 t with h | h
  · rw [hpos h, abs_of_nonneg h, Complex.ofReal_one, mul_one,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · rw [hneg h, abs_of_neg h, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring

/-- On a positive eigenspace of the real squared gradient, the transporter
is two planar rotation formulas separated by a spectral projection.
The projection and normalized skew gradient are actual real operators. -/
theorem exists_real_two_phase_model_of_squared_gradient_level
    (p g : ℝ) (hp1 : 1 < p) (hp2 : p < 2) (hg : 0 < g)
    (W : unitary (E →L[ℝ] E)) (A : E →L[ℝ] E)
    (hA : complexify A = Complex.I • schattenUnitaryGradient p (complexify (W : E →L[ℝ] E)))
    (hAstar : star A = -A) (hAW : Commute A (W : E →L[ℝ] E)) :
    let J := g⁻¹ • A
    ∃ a ∈ Ioo 0 Real.pi, ∃ b ∈ Ioo 0 Real.pi, a ≤ b ∧
      ∃ Q : E →L[ℝ] E, IsSelfAdjoint Q ∧ Commute Q A ∧
        ∀ x : E, (-(A * A)) x = g ^ 2 • x →
          Q (Q x) = Q x ∧
          (W : E →L[ℝ] E) x = Real.cos a • x + Real.sin a • J x +
            ((Real.cos b - Real.cos a) • Q x + (Real.sin b - Real.sin a) • J (Q x)) := by
  let W₀ := (W : E →L[ℝ] E)
  let U : unitary (𝓔 →L[ℂ] 𝓔) :=
    ⟨complexify W₀, (mem_unitary_complexify_iff _).mpr W.property⟩
  let G := schattenUnitaryGradient p (U : 𝓔 →L[ℂ] 𝓔)
  let C := (1 / 2 : ℝ) • (W₀ + star W₀)
  let J := g⁻¹ • A
  obtain ⟨a, ha, b, hb, hab, hlevel⟩ := exists_phases_of_squared_gradient_level p g hp1 hp2 hg
  let Q := (Real.cos b - Real.cos a)⁻¹ • (C - Real.cos a • 1)
  let M : E →L[ℝ] E := Real.cos a • 1 + Real.sin a • J +
    ((Real.cos b - Real.cos a) • Q + (Real.sin b - Real.sin a) • (J * Q))
  have hCstar : star C = C := by
    dsimp only [C]
    rw [star_smul, star_trivial, star_add, star_star, add_comm (star W₀)]
  have hAstarW : Commute A (star W₀) := by
    have hc := hAW.star_star.eq
    rw [hAstar, neg_mul, mul_neg, neg_inj] at hc
    exact hc
  have hAC : Commute A C := (hAW.add_right hAstarW).smul_right _
  have hAQ : Commute A Q :=
    (hAC.sub_right ((Commute.one_right A).smul_right _)).smul_right _
  refine ⟨a, ha, b, hb, hab, Q, ?_, hAQ.symm, ?_⟩
  · change star Q = Q
    dsimp only [Q]
    simp only [star_smul, star_trivial, star_sub, star_one, hCstar]
  obtain ⟨v, t, hv⟩ := exists_unitary_squared_gradient_basis p U
  let f := complexifyStarAlgHom (E := E)
  have hf_smul (r : ℝ) (B : E →L[ℝ] E) : f (r • B) = (r : ℂ) • f B :=
    complexify_real_smul r B
  have hJc : f J = (↑g⁻¹ : ℂ) • (Complex.I • G) := by
    rw [show J = g⁻¹ • A from rfl, hf_smul]
    exact congrArg ((↑g⁻¹ : ℂ) • ·) hA
  have hCc : f C = ((↑(1 / 2 : ℝ)) : ℂ) • ((U : 𝓔 →L[ℂ] 𝓔) + star (U : 𝓔 →L[ℂ] 𝓔)) := by
    dsimp only [C]
    rw [hf_smul, map_add, map_star]
    rfl
  have hQ (i) : f Q (v i) =
      ((Real.cos b - Real.cos a)⁻¹ * (Real.cos |t i| - Real.cos a) : ℝ) • v i := by
    have hC (i) : f C (v i) = Real.cos |t i| • v i := by
      rw [hCc]
      simp only [smul_apply, add_apply,
        (hv i).2.1, (hv i).2.2.1, ← add_smul]
      have hsum : phase (t i) + phase (-t i) = (2 : ℂ) * (Real.cos |t i| : ℂ) := by
        simp only [Complex.exp_mul_I, Complex.ofReal_neg, Complex.sin_neg, Complex.cos_neg,
          ← Complex.ofReal_cos, Real.cos_abs]
        ring
      rw [hsum, smul_smul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, coe_real_smul]
      norm_num
      congr 1
      ring
    dsimp only [Q]
    rw [hf_smul, map_sub, hf_smul (Real.cos a) 1, map_one, smul_apply,
      sub_apply, smul_apply, one_apply_eq_self, hC, ← coe_real_smul, ← sub_smul,
      smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul, coe_real_smul]
  have hJ (i) : f J (v i) = (Complex.I * (grad p (t i) / g : ℝ)) • v i := by
    rw [hJc, smul_apply, smul_apply, (hv i).2.2.2.1, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hcosne (hne : a ≠ b) : Real.cos b - Real.cos a ≠ 0 := by
    apply sub_ne_zero.mpr
    exact (Real.strictAntiOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩
      (lt_of_le_of_ne hab hne)).ne
  have hbasis {L R : E →L[ℝ] E} (h : ∀ i, grad p (t i) ^ 2 = g ^ 2 →
      f L (v i) = f R (v i)) (x : E) (hx : (-(A * A)) x = g ^ 2 • x) : L x = R x := by
    apply ofReal.injective
    have he : (G * G) (ofReal x) = ((g ^ 2 : ℝ) : ℂ) • ofReal x := by
      rw [← complexify_skew_square p W₀ A hA, complexify_ofReal, hx, map_smul, coe_real_smul]
    have hh := apply_eq_on_spectral_level v.toBasis (G * G) (f L) (f R)
      (fun i => ((grad p (t i) ^ 2 : ℝ) : ℂ))
      (fun i => by simpa only [v.coe_toBasis, coe_real_smul] using (hv i).2.2.2.2)
      ((g ^ 2 : ℝ) : ℂ) (fun i hi => by
        rw [v.coe_toBasis]
        exact h i (by exact_mod_cast hi)) (ofReal x) he
    simpa only [complexifyStarAlgHom_apply, complexify_ofReal, f] using hh
  have hM (i) (hi : grad p (t i) ^ 2 = g ^ 2) : f W₀ (v i) = f M (v i) := by
    obtain ⟨hval, hphase⟩ := hlevel _ (hv i).1 hi
    have hrot := rotation_phase_identity p g (t i) hg hval
    have hshow : f W₀ (v i) = phase (t i) • v i := (hv i).2.1
    rw [hshow, hrot]
    simp only [M, map_add, map_mul, hf_smul, map_one, add_apply,
      mul_apply_eq_comp, smul_apply,
      one_apply_eq_self]
    rcases hphase with hphase | hphase
    · have hq : f Q (v i) = 0 := by rw [hQ, hphase, sub_self, mul_zero, zero_smul]
      rw [hphase, hq, map_zero, smul_zero, smul_zero, zero_add, add_zero, hJ]
      rw [smul_smul, ← add_smul]
    · by_cases heq : a = b
      · have hq : f Q (v i) = 0 := by rw [hQ, hphase, heq, sub_self, mul_zero, zero_smul]
        rw [hphase, hq, map_zero, smul_zero, smul_zero, zero_add, add_zero, hJ, heq]
        rw [smul_smul, ← add_smul]
      · have hq : f Q (v i) = v i := by rw [hQ, hphase, inv_mul_cancel₀ (hcosne heq), one_smul]
        rw [hphase, hq, hJ]
        simp only [smul_smul, ← add_smul]
        congr 1
        push_cast
        ring
  have hQQ (i) (hi : grad p (t i) ^ 2 = g ^ 2) : f (Q * Q) (v i) = f Q (v i) := by
    rw [map_mul, mul_apply_eq_comp]
    obtain ⟨_, hphase⟩ := hlevel _ (hv i).1 hi
    rcases hphase with hphase | hphase
    · have hq : f Q (v i) = 0 := by rw [hQ, hphase, sub_self, mul_zero, zero_smul]
      rw [hq, map_zero]
    · by_cases heq : a = b
      · have hq : f Q (v i) = 0 := by rw [hQ, hphase, heq, sub_self, mul_zero, zero_smul]
        rw [hq, map_zero]
      · have hq : f Q (v i) = v i := by rw [hQ, hphase, inv_mul_cancel₀ (hcosne heq), one_smul]
        rw [hq, hq]
  intro x hx
  exact ⟨hbasis hQQ x hx, hbasis hM x hx⟩

end TauCeti.DavisKahan.FiniteDimensional.SchattenPhaseTransition
