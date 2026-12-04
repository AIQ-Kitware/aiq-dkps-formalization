/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.SpectralTheory.Complexification.SubmoduleEquiv
public import ForTauCeti.Analysis.InnerProductSpace.Complexification.FiniteDimensional
public import ForTauCeti.Analysis.InnerProductSpace.Complexification.RealPoints
public import ForTauCeti.Analysis.InnerProductSpace.Projection.ComplexRealBlocks
public import ForTauCeti.Analysis.InnerProductSpace.Projection.TwoBlocks

/-!
# Real blocks of two-phase operators

On a positive real stationary-gradient level the transport has at most two
complex phases. On the underlying real space, multiplication by `I`
commutes with the phase projection and exchanges the two summands of the
conjugation. The two projections and this complex structure give a complete
common invariant decomposition into real blocks of dimension at most four.

This file certifies the two-phase algebraic reduction. The derivation of
these hypotheses from real transport stationarity and the final matching
minimum are separate steps.
-/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open TauCeti.RealComplexification
open TauCeti.DavisKahan.Foundation.RealComplexification
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem invariant_complexifySubmodule_of_parts
    (A : RealComplexification E →L[ℂ] RealComplexification E) (K : Submodule ℝ E)
    (hX : ∀ x ∈ K, realPartOperator A x ∈ K)
    (hY : ∀ x ∈ K, imaginaryPartOperator A x ∈ K) :
    ∀ z ∈ complexifySubmodule K, A z ∈ complexifySubmodule K := by
  intro z hz
  rw [mem_complexifySubmodule] at hz ⊢
  rw [re_apply_eq_parts, im_apply_eq_parts]
  exact ⟨K.sub_mem (hX _ hz.1) (hY _ hz.2),
    K.add_mem (hY _ hz.1) (hX _ hz.2)⟩

private theorem isOrtho_complexifySubmodule
    (K L : Submodule ℝ E) (hKL : K.IsOrtho L) :
    (complexifySubmodule K).IsOrtho (complexifySubmodule L) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro z hz w hw
  rw [mem_complexifySubmodule] at hz hw
  apply Complex.ext <;>
    simp [inner_apply, hKL.inner_eq hz.1 hw.1, hKL.inner_eq hz.2 hw.2,
      hKL.inner_eq hz.1 hw.2, hKL.inner_eq hz.2 hw.1]

private theorem sup_complexifySubmodule_eq_top
    (F : Finset (Submodule ℝ E)) (hF : F.sup id = ⊤) :
    F.sup (fun K => complexifySubmodule K) = ⊤ := by
  classical
  let S := F.sup (fun K => complexifySubmodule K)
  let T := (S.restrictScalars ℝ).comap ofReal.toLinearMap
  have hle : F.sup id ≤ T := by
    apply Finset.sup_le
    intro K hK x hx
    have hKS : complexifySubmodule K ≤ S := Finset.le_sup hK
    exact hKS ((ofReal_mem_complexifySubmodule_iff K x).mpr hx)
  have hof (x : E) : ofReal x ∈ S := by
    rw [hF] at hle
    exact hle (Submodule.mem_top)
  apply top_unique
  intro z _
  rw [eq_ofReal_add_I_smul_ofReal z]
  exact S.add_mem (hof _) (S.smul_mem _ (hof _))

/-- A two-phase operator and coordinate conjugation have a complete common
orthogonal invariant decomposition into blocks of real dimension at most four.
The blocks come from actual Hermitian spectral projection data. -/
theorem exists_orthogonal_small_real_blocks_of_two_phase
    [FiniteDimensional ℝ E]
    (A V : RealComplexification E →L[ℂ] RealComplexification E)
    (hA : IsStarProjection A) (a b : ℂ) (hV : V = a • 1 + b • A) :
    ∃ F : Finset (Submodule ℝ E),
      (∀ K ∈ F, K ≠ ⊥ ∧ Module.finrank ℝ K ≤ 2 ∧
        Module.finrank ℂ (complexifySubmodule K) ≤ 2 ∧
        Module.finrank ℝ (complexifySubmodule K) ≤ 4 ∧
        (∀ z ∈ complexifySubmodule K, V z ∈ complexifySubmodule K) ∧
        (∀ z ∈ complexifySubmodule K, conjugation z ∈ complexifySubmodule K)) ∧
      (F : Set (Submodule ℝ E)).Pairwise
        (fun K L => (complexifySubmodule K).IsOrtho (complexifySubmodule L)) ∧
      F.sup (fun K => complexifySubmodule K) = ⊤ := by
  obtain ⟨F, hF, hpair, hspan⟩ :=
    exists_orthogonal_real_blocks_of_isStarProjection A hA
  refine ⟨F, ?_, ?_, sup_complexifySubmodule_eq_top F hspan⟩
  · intro K hK
    obtain ⟨hK0, hdim, hX, hY⟩ := hF K hK
    have hdimC : Module.finrank ℂ (complexifySubmodule K) = Module.finrank ℝ K := by
      rw [← (complexifySubmoduleEquiv K).toLinearEquiv.finrank_eq, finrank_complex]
    have hdimR := Module.finrank_mul_finrank ℝ ℂ (complexifySubmodule K)
    rw [Complex.finrank_real_complex, hdimC] at hdimR
    refine ⟨hK0, hdim, hdimC ▸ hdim, by omega, ?_, ?_⟩
    · intro z hz
      rw [hV]
      change a • z + b • A z ∈ complexifySubmodule K
      exact (complexifySubmodule K).add_mem ((complexifySubmodule K).smul_mem _ hz)
        ((complexifySubmodule K).smul_mem _
          (invariant_complexifySubmodule_of_parts A K hX hY z hz))
    · intro z hz
      exact (conjugation_mem_complexifySubmodule_iff K z).mpr hz
  · intro K hK L hL hKL
    exact isOrtho_complexifySubmodule K L (hpair hK hL hKL)

section AbstractConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- Two-phase operators on an abstract complex Hilbert space admit complete
orthogonal invariant blocks of complex dimension at most two, simultaneously
invariant under any specified isometric conjugation. Thus each is a real
block of dimension at most four in the stationary transport problem. -/
theorem exists_orthogonal_blocks_of_two_phase_and_conjugation
    (J : H →ₛₗ[starRingEnd ℂ] H) (hJ : Isometry J)
    (hinv : Function.Involutive J)
    (A V : H →L[ℂ] H) (hA : IsStarProjection A)
    (a b : ℂ) (hV : V = a • 1 + b • A) :
    ∃ G : Finset (Submodule ℂ H),
      (∀ K ∈ G, K ≠ ⊥ ∧ Module.finrank ℂ K ≤ 2 ∧
        Module.finrank ℝ K ≤ 4 ∧
        (∀ x ∈ K, V x ∈ K) ∧ (∀ x ∈ K, J x ∈ K)) ∧
      (G : Set (Submodule ℂ H)).Pairwise Submodule.IsOrtho ∧ G.sup id = ⊤ := by
  classical
  let C := (conjugationRealIsometry J hJ).toContinuousLinearMap
  let P : H →L[ℝ] H := (1 / 2 : ℝ) • (1 + C)
  let Q := A.restrictScalars ℝ
  let I := ((Complex.I • 1 : H →L[ℂ] H)).restrictScalars ℝ
  have hCapply (x : H) : C x = J x := conjugationRealIsometry_apply J hJ x
  have hPapply (x : H) : P x = (1 / 2 : ℝ) • (x + C x) := rfl
  have hIapply (x : H) : I x = Complex.I • x := rfl
  have hP : IsStarProjection P := by
    refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_⟩
    · change P * P = P
      ext x
      change P (P x) = P x
      rw [hPapply, hPapply, map_smul, map_add, hCapply (C x), hCapply x, hinv x]
      module
    · intro x y
      have hC : ⟪J x, y⟫_ℝ = ⟪x, J y⟫_ℝ := by
        have h := (conjugationRealIsometry J hJ).inner_map_map x (J y)
        simpa only [conjugationRealIsometry_apply, hinv y] using h
      change ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ
      simp only [hPapply, real_inner_smul_left, real_inner_smul_right,
        inner_add_left, inner_add_right, hCapply, hC]
  have hQ : IsStarProjection Q := by
    refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_⟩
    · change Q * Q = Q
      ext x
      change A (A x) = A x
      exact congrArg (fun B : H →L[ℂ] H => B x) hA.isIdempotentElem.eq
    · intro x y
      exact congrArg Complex.re (hA.isSelfAdjoint.isSymmetric x y)
  have hIstar : star I = -I := by
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    change (⟪x, Complex.I • y⟫_ℂ).re = (⟪-(Complex.I • x), y⟫_ℂ).re
    simp only [inner_smul_right, inner_neg_left, inner_smul_left, Complex.conj_I, neg_mul, neg_neg]
  have hIsq : I * I = -1 := by
    ext x
    change I (I x) = -x
    rw [hIapply, hIapply, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hPI : P * I = I * (1 - P) := by
    ext x
    change P (I x) = I (x - P x)
    rw [hPapply, map_sub, hCapply, hIapply, map_smulₛₗ, Complex.conj_I, neg_smul,
      hPapply, map_smul, map_add, hIapply, hIapply, hCapply]
    module
  have hQI : Commute Q I := by
    change Q * I = I * Q
    ext x
    change A (Complex.I • x) = Complex.I • A x
    exact map_smul A _ _
  obtain ⟨F, hF, horth, hspan⟩ :=
    TauCeti.exists_orthogonal_blocks_of_projections_and_complexStructure
      P Q I hP hQ hIstar hIsq hPI hQI
  let complexSpan (K : Submodule ℝ H) := Submodule.span ℂ (K : Set H)
  have hmem (K : Submodule ℝ H) (hK : K ∈ F) (x : H) :
      x ∈ complexSpan K ↔ x ∈ K := by
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem _ hy => exact hy
      | zero => exact K.zero_mem
      | add _ _ _ _ hy hz => exact K.add_mem hy hz
      | smul c y _ hy =>
        have hcy : c • y = c.re • y + c.im • (Complex.I • y) := by
          conv_lhs => rw [← Complex.re_add_im c]
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [hcy]
        exact K.add_mem (K.smul_mem _ hy) (K.smul_mem _ ((hF K hK).2.2.2.2 y hy))
    · intro hx
      exact Submodule.subset_span (R := ℂ) (s := (K : Set H)) hx
  let G := F.image complexSpan
  refine ⟨G, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hK0, hdim, hPK, hQK, _⟩ := hF K hK
    have hreal : (complexSpan K).restrictScalars ℝ = K :=
      Submodule.ext (hmem K hK)
    have hdimEq : Module.finrank ℝ (complexSpan K) = Module.finrank ℝ K := by
      change Module.finrank ℝ ((complexSpan K).restrictScalars ℝ) = _
      rw [hreal]
    have hdimR := Module.finrank_mul_finrank ℝ ℂ (complexSpan K)
    rw [Complex.finrank_real_complex, hdimEq] at hdimR
    refine ⟨?_, by omega, hdimEq.le.trans hdim, ?_, ?_⟩
    · intro hz
      apply hK0
      rw [← hreal, hz, Submodule.restrictScalars_bot]
    · intro x hx
      have hAx : A x ∈ complexSpan K :=
        (hmem K hK _).mpr (hQK x ((hmem K hK x).mp hx))
      rw [hV]
      exact (complexSpan K).add_mem ((complexSpan K).smul_mem a hx)
        ((complexSpan K).smul_mem b hAx)
    · intro x hx
      have hx' := (hmem K hK x).mp hx
      apply (hmem K hK _).mpr
      have hJx : J x = (2 : ℝ) • P x - x := by
        rw [hPapply, hCapply]
        module
      rw [hJx]
      exact K.sub_mem (K.smul_mem _ (hPK x hx')) hx'
  · intro S hS T hT hST
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hT
    have hKL := horth hK hL (fun h => hST (congrArg complexSpan h))
    rw [Submodule.isOrtho_iff_inner_eq]
    intro x hx y hy
    have hx' := (hmem K hK x).mp hx
    have hy' := (hmem L hL y).mp hy
    have hre : (⟪x, y⟫_ℂ).re = 0 := hKL.inner_eq hx' hy'
    have him : (⟪x, Complex.I • y⟫_ℂ).re = 0 :=
      hKL.inner_eq hx' ((hF L hL).2.2.2.2 y hy')
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, neg_eq_zero] at him
    exact Complex.ext (by simpa using hre) (by simpa using him)
  · have hle : F.sup id ≤ (G.sup id).restrictScalars ℝ := by
      apply Finset.sup_le
      intro K hK x hx
      have hKG : complexSpan K ≤ G.sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨K, hK, rfl⟩)
      exact hKG ((hmem K hK x).mpr hx)
    rw [hspan, top_le_iff, Submodule.restrictScalars_eq_top_iff] at hle
    exact hle

end AbstractConjugation

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
