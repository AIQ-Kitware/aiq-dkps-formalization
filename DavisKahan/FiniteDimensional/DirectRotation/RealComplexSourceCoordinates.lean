/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import ForTauCeti.Analysis.InnerProductSpace.Complexification.RealPoints
public import ForTauCeti.Analysis.InnerProductSpace.Complexification.SingularValues
public import TauCeti.LinearAlgebra.Matrix.Realify
public import TauCeti.Analysis.Matrix.EuclideanLin
public import ForTauCeti.Analysis.InnerProductSpace.SpectralTrace
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Orthonormal coordinates adapted to a complex conjugation -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open scoped InnerProductSpace
open TauCeti.RealComplexification

variable {H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [FiniteDimensional ℝ R]

local instance realCoordinatesInnerProduct : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

/-- An isometric conjugation has an orthonormal complex basis of fixed
vectors. It is obtained by complexifying an orthonormal basis of its
real fixed space. -/
theorem exists_orthonormalBasis_fixed_by_conjugation
    (J : H →ₛₗ[starRingEnd ℂ] H) (hJ : Isometry J) (hinvol : Function.Involutive J)
    (n : ℕ) (hn : Module.finrank ℂ H = n) :
    ∃ b : OrthonormalBasis (Fin n) ℂ H, ∀ i, J (b i) = b i := by
  let F := realPoints J
  let e := realPointsComplexificationEquiv J hJ hinvol
  have hrank : Module.finrank ℝ F = n :=
    finrank_complex.symm.trans (e.toLinearEquiv.finrank_eq.trans hn)
  let b := (stdOrthonormalBasis ℝ F).reindex (finCongr hrank)
  obtain ⟨c, hc⟩ := exists_orthonormalBasis_ofReal b
  refine ⟨c.map e, fun i => ?_⟩
  change J (e (c i)) = e (c i)
  rw [realPointsComplexificationEquiv_conjugation J hJ hinvol, hc, conjugation_ofReal]

/-- A real isometric identification of a complex Hilbert space sends a
complex orthonormal basis and its imaginary multiples to a real orthonormal
basis. Intertwining maps in these bases are related by matrix realification. -/
theorem exists_orthonormalBasis_realify
    (e : H → R) (he : ∀ x y, ⟪e x, e y⟫_ℝ = (⟪x, y⟫_ℂ).re)
    (n : ℕ) (hrank : Module.finrank ℝ R = 2 * n)
    (b : OrthonormalBasis (Fin n) ℂ H) :
    ∃ c : OrthonormalBasis (Fin n ⊕ Fin n) ℝ R,
      (∀ i, c (Sum.inl i) = e (b i)) ∧ (∀ i, c (Sum.inr i) = e (Complex.I • b i)) ∧
      ∀ (A : H →ₗ[ℂ] H) (B : R →ₗ[ℝ] R), (∀ z, B (e z) = e (A z)) →
        LinearMap.toMatrixOrthonormal c B =
          (LinearMap.toMatrixOrthonormal b A).realify := by
  classical
  let v : Fin n ⊕ Fin n → R := Sum.elim (fun i => e (b i)) (fun i => e (Complex.I • b i))
  have hv (i j : Fin n ⊕ Fin n) : ⟪v i, v j⟫_ℝ = if i = j then (1 : ℝ)^2 else 0 := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [v, Sum.elim_inl, Sum.elim_inr, he,
        inner_smul_left, inner_smul_right, b.inner_eq_ite, Complex.conj_I] <;>
      split_ifs <;> simp_all
  obtain ⟨c, hc⟩ := OrthonormalBasis.exists_smul_eq_of_inner_eq_ite
    (by simpa [two_mul] using hrank) v (fun _ => 1) hv
  have hcv (i) : c i = v i := by simpa using (hc i).symm
  refine ⟨c, fun i => hcv (Sum.inl i), fun i => hcv (Sum.inr i), ?_⟩
  intro A B hB
  ext (i | i) (j | j) <;>
    simp only [LinearMap.toMatrixOrthonormal_apply_apply, hcv, v, Sum.elim_inl,
      Sum.elim_inr, hB, he, map_smul, inner_smul_left,
      inner_smul_right, Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
      Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, Complex.conj_I] <;>
    simp [Complex.mul_re, Complex.mul_im]

/-- An orthonormal matrix of a two-dimensional unitary with positive
principal phases has a diagonalization with those phases in decreasing order. -/
theorem exists_ordered_phase_diagonalization
    (V : H ≃ₗᵢ[ℂ] H) (b : OrthonormalBasis (Fin 2) ℂ H)
    (hph : ∀ (x : H) (t : ℝ), x ≠ 0 → |t| ≤ Real.pi →
      V x = Complex.exp ((t : ℂ) * Complex.I) • x → t ∈ Set.Ioo 0 Real.pi) :
    ∃ (Z : Matrix.unitaryGroup (Fin 2) ℂ) (m a : ℝ),
      0 ≤ a ∧ a ≤ m ∧ m + a ≤ Real.pi ∧
      LinearMap.toMatrixOrthonormal b V.toLinearMap =
        (Z : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal ![Complex.exp ((↑(m + a) : ℂ) * Complex.I),
            Complex.exp ((↑(m - a) : ℂ) * Complex.I)] *
          star (Z : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let U := Unitary.linearIsometryEquiv.symm V
  have hUV : (U : H →L[ℂ] H) = (V : H →L[ℂ] H) :=
    Unitary.coe_symm_linearIsometryEquiv_apply V
  have hnormal := ContinuousLinearMap.isStarNormal_toLinearMap (U : H →L[ℂ] H)
  have : IsStarNormal V.toLinearMap := by
    change IsStarNormal (V : H →L[ℂ] H).toLinearMap
    rwa [← hUV]
  obtain ⟨v, d, hv⟩ := LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    V.toLinearMap (ι := Fin 2) (Module.finrank_eq_card_basis b.toBasis).symm
  let t := Complex.arg ∘ d
  have hphase (i) : Complex.exp ((t i : ℂ) * Complex.I) = d i := by
    have hn := congrArg norm (hv i)
    change ‖V (v i)‖ = ‖d i • v i‖ at hn
    rw [V.norm_map, norm_smul, v.norm_eq_one, mul_one] at hn
    simpa only [t, Function.comp_apply, ← hn, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (d i)
  have ht (i) : t i ∈ Set.Ioo 0 Real.pi :=
    hph (v i) (t i) (by intro h; simpa [h] using v.norm_eq_one i)
      (Complex.abs_arg_le_pi _) (by rw [hphase]; exact hv i)
  let π := Tuple.sortDesc t
  let w := v.reindex π.symm
  let T := b.repr.trans w.repr.symm
  have hT (i : Fin 2) : T (b i) = v (π i) := by
    simp [T, w, OrthonormalBasis.reindex_apply]
  let M := LinearMap.toMatrixOrthonormal b
  let Z : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨M T.toLinearMap, T.toMatrix_mem_unitaryGroup b b⟩
  let m := (t (π 0) + t (π 1)) / 2
  let a := (t (π 0) - t (π 1)) / 2
  have hplus : m + a = t (π 0) := by dsimp [m, a]; ring
  have hminus : m - a = t (π 1) := by dsimp [m, a]; ring
  have horder : t (π 1) ≤ t (π 0) :=
    Tuple.antitone_sortDesc t (show (0 : Fin 2) ≤ 1 by decide)
  refine ⟨Z, m, a, by dsimp [a]; linarith, by linarith [(ht (π 1)).1],
    by rw [hplus]; exact (ht _).2.le, ?_⟩
  rw [hplus, hminus, hphase, hphase]
  have he : ![d (π 0), d (π 1)] = d ∘ π := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  let D := M.symm (Matrix.diagonal (d ∘ π))
  have hD : M D = Matrix.diagonal (d ∘ π) := M.apply_symm_apply _
  have hDb (i : Fin 2) : D (b i) = d (π i) • b i := by
    change (Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal (d ∘ π))) (b i) = _
    rw [← b.coe_toBasis, Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  have hcomm : V.toLinearMap * T.toLinearMap = T.toLinearMap * D := by
    apply b.toBasis.ext
    intro i
    change V (T (b i)) = T (D (b i))
    rw [hT, hDb, map_smul, hT]
    exact hv (π i)
  have hmat := congrArg M hcomm
  rw [map_mul, map_mul, hD] at hmat
  change M V.toLinearMap * (Z : Matrix (Fin 2) (Fin 2) ℂ) =
    (Z : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (d ∘ π) at hmat
  rw [← hmat, mul_assoc, Matrix.mem_unitaryGroup_iff.mp Z.property, Matrix.mul_one]

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
