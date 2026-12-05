/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.RealComplexSourceCoordinates
public import DavisKahan.FiniteDimensional.DirectRotation.PrincipalCosineCoordinates
public import DavisKahan.FiniteDimensional.DirectRotation.RealFourComplexLowerBound
public import DavisKahan.FiniteDimensional.DirectRotation.RealFourSchattenNorm

/-! # The paired cost from source-adapted complex coordinates -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open SchattenPhaseTransition
open scoped ENNReal InnerProductSpace

variable {H N : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup N] [InnerProductSpace ℝ N]
  [FiniteDimensional ℝ N]

/-- A complex unitary acting on its underlying real space has determinant one. -/
theorem det_eq_one_of_complex_coordinates
    (hNdim : Module.finrank ℝ N = 4) (V : N ≃ₗᵢ[ℝ] N) (T : H ≃ₗᵢ[ℂ] H)
    (e : H → N) (heinner : ∀ x y, ⟪e x, e y⟫_ℝ = (⟪x, y⟫_ℂ).re)
    (hVe : ∀ z, V (e z) = e (T z)) (b : OrthonormalBasis (Fin 2) ℂ H) :
    LinearMap.det V.toLinearMap = 1 := by
  obtain ⟨c, _, _, hmatrix⟩ :=
    exists_orthonormalBasis_realify e heinner 2 (by simpa using hNdim) b
  have hm := hmatrix T.toLinearMap V.toLinearMap hVe
  let W : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨LinearMap.toMatrixOrthonormal b T.toLinearMap, T.toMatrix_mem_unitaryGroup b b⟩
  have hdet := (Matrix.det_of_mem_unitary W.property).2
  rw [Complex.star_def, Complex.mul_conj] at hdet
  have hdetReal : Complex.normSq (W : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by exact_mod_cast hdet
  rw [← LinearMap.det_toMatrix c.toBasis]
  change (LinearMap.toMatrixOrthonormal c V.toLinearMap).det = _
  rw [hm, Matrix.det_realify]
  exact hdetReal

/-- A rank-two transporter in source-adapted complex coordinates with
positive principal phases dominates the paired Schatten cost. -/
theorem schatten_edge_bound_of_complex_coordinates
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (A : Submodule ℝ N) (hAdim : Module.finrank ℝ A = 2) (hNdim : Module.finrank ℝ N = 4)
    (V : N ≃ₗᵢ[ℝ] N) (T : H ≃ₗᵢ[ℂ] H)
    (e : H → N) (heinner : ∀ x y, ⟪e x, e y⟫_ℝ = (⟪x, y⟫_ℂ).re)
    (hVe : ∀ z, V (e z) = e (T z)) (b : OrthonormalBasis (Fin 2) ℂ H)
    (hsource : ∀ i, e (b i) ∈ A)
    (hph : ∀ (x : H) (t : ℝ), x ≠ 0 → |t| ≤ Real.pi →
      T x = Complex.exp ((t : ℂ) * Complex.I) • x → t ∈ Set.Ioo 0 Real.pi) :
    let B := A.map V.toLinearMap
    let h := (A.principalAngles B 0 + A.principalAngles B 1) / 2
    let d := (A.principalAngles B 0 - A.principalAngles B 1) / 2
    2 * phasePower p.toReal h (max d (optimalPhase p.toReal h)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ N N p
          (LinearMap.id - V.toLinearMap) ^ p.toReal := by
  classical
  let B := A.map V.toLinearMap
  let h := (A.principalAngles B 0 + A.principalAngles B 1) / 2
  let d := (A.principalAngles B 0 - A.principalAngles B 1) / 2
  obtain ⟨c, hcre, _, hmatrix⟩ :=
    exists_orthonormalBasis_realify e heinner 2 (by simpa using hNdim) b
  have hm := hmatrix T.toLinearMap V.toLinearMap hVe
  obtain ⟨Z, m, a, ha, ham, hmπ, hdiag⟩ := exists_ordered_phase_diagonalization T b hph
  let W : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨LinearMap.toMatrixOrthonormal b T.toLinearMap, T.toMatrix_mem_unitaryGroup b b⟩
  have hA (i : Fin 2) : c (Sum.inl i) ∈ A := hcre i ▸ hsource i
  let uvec (i : Fin 2) : A := ⟨c (Sum.inl i), hA i⟩
  have hu (i j : Fin 2) : ⟪uvec i, uvec j⟫_ℝ = if i = j then (1 : ℝ)^2 else 0 := by
    change ⟪c (Sum.inl i), c (Sum.inl j)⟫_ℝ = _
    simp [c.inner_eq_ite]
  obtain ⟨u, hu⟩ := OrthonormalBasis.exists_smul_eq_of_inner_eq_ite (by simpa using hAdim)
    uvec (fun _ => 1) hu
  have hBdim : Module.finrank ℝ B = 2 := (V.toLinearEquiv.finrank_map_eq A).trans hAdim
  let w : OrthonormalBasis (Fin 2) ℝ B := u.map (V.submoduleMap A)
  have hwV (i : Fin 2) : (w i : N) = V (u i : N) := rfl
  have huw (i : Fin 2) : (u i : N) = c (Sum.inl i) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, one_smul] using
      congrArg (fun x : A => (x : N)) (hu i).symm
  have hC : Matrix.of (fun i j => ⟪(u i : N), (w j : N)⟫_ℝ) =
      (W : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re := by
    ext i j
    have hentry := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ =>
      M (Sum.inl i) (Sum.inl j)) hm
    rw [Matrix.of_apply, hwV, huw, huw]
    change ⟪c (Sum.inl i), V.toLinearMap (c (Sum.inl j))⟫_ℝ = _
    simpa only [W, Matrix.map_apply, LinearMap.toMatrixOrthonormal_apply_apply,
      Matrix.realify_apply_inl_inl, RCLike.re_to_complex] using hentry
  obtain ⟨hmax, hsum⟩ := real_part_singular_angle_bounds W Z m a ha ham hmπ hdiag
  have hang (i : Fin 2) : Real.arccos ((Matrix.toEuclideanLin
      ((W : Matrix (Fin 2) (Fin 2) ℂ).map Complex.re)).singularValues i) =
      A.principalAngles B (Fin.rev i) := by
    rw [← hC, overlap_singularValues_eq_cos_principalAngles A B 2 hAdim hBdim u w i,
      Real.arccos_cos (A.principalAngles_nonneg B _) ((A.principalAngles_le_pi_div_two B _).trans
        (by linarith [Real.pi_pos]))]
  have hmax' := hmax 1
  rw [hang] at hmax'
  change A.principalAngles B 0 ≤ m + a at hmax'
  have hsum' : A.principalAngles B 1 + A.principalAngles B 0 ≤ 2 * m := by
    rw [Fin.sum_univ_two, hang, hang] at hsum
    exact hsum
  have hd : 0 ≤ d := by
    dsimp [d]
    linarith [A.principalAngles_antitone B (show (0 : ℕ) ≤ 1 by omega)]
  have hdh : d ≤ h := by dsimp [d, h]; linarith [A.principalAngles_nonneg B 1]
  have hh : h ≤ Real.pi / 2 := by
    dsimp [h]
    linarith [A.principalAngles_le_pi_div_two B 0, A.principalAngles_le_pi_div_two B 1]
  have hbound := fourEdgeCost_le_realify_displacement W Z p.toReal h d m a hp1 hp2
    ha ham hmπ hd hdh hh (by dsimp [h, d]; linarith) (by dsimp [h]; linarith) hdiag
  have hcost : realSpectralDisplacementCost (fun s => s ^ p.toReal) V.toLinearMap =
      fourDisplacementCost (fun s => s ^ p.toReal) (W : Matrix (Fin 2) (Fin 2) ℂ).realify := by
    have hsv := c.singularValues_toMatrixOrthonormal (LinearMap.id - V.toLinearMap)
    rw [map_sub, show LinearMap.toMatrixOrthonormal c (LinearMap.id : N →ₗ[ℝ] N) = 1 from
      map_one (LinearMap.toMatrixOrthonormal c), hm, map_sub, Matrix.toLpLin_one] at hsv
    unfold realSpectralDisplacementCost fourDisplacementCost
    rw [hNdim, ← hsv]
  rw [realSpectralDisplacementCost_eq_schatten_rpow p hp] at hcost
  exact hcost.symm ▸ hbound

/-- A real rank-two transporter represented by a complex unitary in
source-adapted coordinates has determinant one and dominates the paired
phase cost if its two principal phases are positive. -/
theorem det_and_schatten_edge_bound_of_complex_coordinates
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (A : Submodule ℝ N) (hAdim : Module.finrank ℝ A = 2) (hNdim : Module.finrank ℝ N = 4)
    (V : N ≃ₗᵢ[ℝ] N) (T : H ≃ₗᵢ[ℂ] H)
    (e : H → N) (heinner : ∀ x y, ⟪e x, e y⟫_ℝ = (⟪x, y⟫_ℂ).re)
    (hVe : ∀ z, V (e z) = e (T z)) (b : OrthonormalBasis (Fin 2) ℂ H)
    (hsource : ∀ i, e (b i) ∈ A)
    (hph : ∀ (x : H) (t : ℝ), x ≠ 0 → |t| ≤ Real.pi →
      T x = Complex.exp ((t : ℂ) * Complex.I) • x → t ∈ Set.Ioo 0 Real.pi) :
    let B := A.map V.toLinearMap
    let h := (A.principalAngles B 0 + A.principalAngles B 1) / 2
    let d := (A.principalAngles B 0 - A.principalAngles B 1) / 2
    LinearMap.det V.toLinearMap = 1 ∧
      2 * phasePower p.toReal h (max d (optimalPhase p.toReal h)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ N N p
          (LinearMap.id - V.toLinearMap) ^ p.toReal :=
  ⟨det_eq_one_of_complex_coordinates hNdim V T e heinner hVe b,
    schatten_edge_bound_of_complex_coordinates p hp hp1 hp2 A hAdim hNdim V T e heinner hVe b hsource hph⟩

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
