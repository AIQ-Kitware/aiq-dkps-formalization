/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealStationarity
public import ForTauCeti.Analysis.InnerProductSpace.Complexification.UnitaryTransport

/-! # The real skew-adjoint gradient of subspace transport -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.SchattenPhaseTransition

open TauCeti.RealComplexification
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "𝓔" => RealComplexification E

/-- Multiplication by `i` turns the Hermitian gradient into the
complexification of a real skew-adjoint operator. -/
theorem exists_real_skew_schatten_gradient (p : ℝ) (W : unitary (E →L[ℝ] E)) :
    let U := complexify (W : E →L[ℝ] E)
    ∃ A : E →L[ℝ] E, complexify A = Complex.I • schattenUnitaryGradient p U ∧
      star A = -A ∧ Commute A (W : E →L[ℝ] E) := by
  let U := complexify (W : E →L[ℝ] E)
  let G := schattenUnitaryGradient p U
  let A := realPartOperator (Complex.I • G)
  have hU : U ∈ unitary (𝓔 →L[ℂ] 𝓔) := (mem_unitary_complexify_iff _).mpr W.property
  have := isStarNormal_of_mem_unitary hU
  have hGc : conjugateOperator G = -G :=
    conjugateOperator_schattenUnitaryGradient _ _ (conjugateOperator_complexify _)
  have hreal : conjugateOperator (Complex.I • G) = Complex.I • G := by
    rw [conjugateOperator_complex_smul, hGc]
    rw [Complex.conj_I]
    rw [neg_smul, smul_neg, neg_neg]
  have hA : complexify A = Complex.I • G := complexify_realPartOperator hreal
  let f := complexifyStarAlgHom (E := E)
  have hf : Function.Injective f := complexify_injective
  refine ⟨A, hA, hf ?_, ?_⟩
  · rw [map_star, map_neg]
    change star (complexify A) = -complexify A
    rw [hA, star_smul, (isSelfAdjoint_schattenUnitaryGradient p U).star_eq]
    rw [Complex.star_def, Complex.conj_I]
    exact neg_smul _ _
  · change A * (W : E →L[ℝ] E) = (W : E →L[ℝ] E) * A
    apply hf
    rw [map_mul, map_mul]
    change complexify A * U = U * complexify A
    rw [hA, smul_mul_assoc, mul_smul_comm, (commute_schattenUnitaryGradient p U).eq]

/-- Descend the stationarity identity to the real transporter. Its skew
gradient exchanges the two summands of the source projection. -/
theorem exists_real_skew_schatten_gradient_of_isMinOn
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hp1 : 1 < p.toReal)
    (P : E →L[ℝ] E) (hP : IsStarProjection P) (W : unitary (E →L[ℝ] E))
    (hmin : IsMinOn
      (fun V : E →L[ℝ] E => UnitarilyInvariantSeminorm.schatten ℝ E E p
        (LinearMap.id - V.toLinearMap) ^ p.toReal)
      {V | V ∈ unitary (E →L[ℝ] E) ∧
        V * P * star V = (W : E →L[ℝ] E) * P * star (W : E →L[ℝ] E)} (W : E →L[ℝ] E)) :
    let U := complexify (W : E →L[ℝ] E)
    ∃ A : E →L[ℝ] E, complexify A = Complex.I • schattenUnitaryGradient p.toReal U ∧
      star A = -A ∧ Commute A (W : E →L[ℝ] E) ∧ A * P = (1 - P) * A := by
  let Wc : unitary (𝓔 →L[ℂ] 𝓔) :=
    ⟨complexify (W : E →L[ℝ] E), (mem_unitary_complexify_iff _).mpr W.property⟩
  let f := complexifyStarAlgHom (E := E)
  let Pc := f P
  let G := schattenUnitaryGradient p.toReal (Wc : 𝓔 →L[ℂ] 𝓔)
  have hPc : IsStarProjection Pc := ⟨by change f P * f P = f P; rw [← map_mul, hP.isIdempotentElem.eq], by
    change star (f P) = f P
    rw [← map_star, hP.isSelfAdjoint.star_eq]⟩
  have hminc := isMinOn_complexify_transport_of_real p hp P (W : E →L[ℝ] E) hmin
  have hstation := gradient_reflection_conjugate_eq_neg_of_isLocalMinOn_real_transports
    p hp hp1 Pc _ hPc (conjugateOperator_complexify P) Wc (conjugateOperator_complexify _) rfl
    hminc.isLocalMinOn
  obtain ⟨A, hA, hstar, hcomm⟩ := exists_real_skew_schatten_gradient p.toReal W
  let R := (2 : ℂ) • Pc - 1
  have hR : R * R = 1 := by
    dsimp only [R]
    simp only [two_smul]
    have := hPc.isIdempotentElem.eq
    noncomm_ring [this]
  have hr : R * G * R = -G := hstation
  have hanti : R * G = -(G * R) := by
    have h := congrArg (· * R) hr
    rw [mul_assoc (R * G), hR, mul_one, neg_mul] at h
    exact h
  have hPG : G * Pc = (1 - Pc) * G := by
    dsimp only [R] at hanti
    rw [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_one] at hanti
    have he : (2 : ℂ) • (G * Pc + Pc * G - G) = 0 := by
      linear_combination (norm := module) hanti
    have h := (smul_eq_zero.mp he).resolve_left (by norm_num)
    rw [sub_eq_zero] at h
    rw [sub_mul, one_mul, eq_sub_iff_add_eq]
    exact h
  refine ⟨A, hA, hstar, hcomm, ?_⟩
  apply (show Function.Injective f from complexify_injective)
  rw [map_mul, map_mul, map_sub, map_one]
  change complexify A * Pc = (1 - Pc) * complexify A
  rw [hA, smul_mul_assoc, mul_smul_comm]
  exact congrArg (Complex.I • ·) hPG

end TauCeti.DavisKahan.FiniteDimensional.SchattenPhaseTransition
