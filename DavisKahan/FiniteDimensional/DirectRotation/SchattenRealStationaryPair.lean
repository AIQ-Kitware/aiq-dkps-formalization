/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.RealDoubledBlockIsometry
public import DavisKahan.FiniteDimensional.DirectRotation.RealComplexSourceCoordinates
public import DavisKahan.FiniteDimensional.DirectRotation.PrincipalCosineCoordinates
public import DavisKahan.FiniteDimensional.DirectRotation.RealFourComplexLowerBound
public import DavisKahan.FiniteDimensional.DirectRotation.RealFourSchattenNorm
public import DavisKahan.FiniteDimensional.DirectRotation.RealBlockRank
public import DavisKahan.FiniteDimensional.DirectRotation.SchattenGradientSpectrum

/-! # Schatten lower bound on an actual stationary pair -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open TauCeti.RealComplexification
open TauCeti.DavisKahan.Foundation.RealComplexification
open SchattenPhaseTransition
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

local notation "𝓔" => RealComplexification E

/-- A balanced four-dimensional stationary block needs only the paired
phase lower bound. Its positive gradient half gives the complex structure
and supplies the common sign of its two phases. Its real determinant is one. -/
theorem stationary_pair_det_and_schatten_edge_bound
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (K : Submodule ℂ 𝓔) (hKC : ∀ z, K.reflection (conjugation z) = conjugation (K.reflection z))
    (U : unitary (𝓔 →L[ℂ] 𝓔)) (hUC : conjugateOperator (U : 𝓔 →L[ℂ] 𝓔) = U)
    (N : Submodule ℝ E) (V : N ≃ₗᵢ[ℝ] N)
    (hV : ∀ x : N, (V x : E) = realify (U : 𝓔 →L[ℂ] 𝓔) x)
    (hNdim : Module.finrank ℝ N = 4) (g : ℝ) (hg : 0 < g) (S : Submodule ℂ 𝓔)
    (hSg : S ≤ Module.End.eigenspace
      (schattenUnitaryGradient p.toReal (U : 𝓔 →L[ℂ] 𝓔)).toLinearMap (g : ℂ))
    (hSS : S.IsOrtho (S.map K.reflection.toLinearMap))
    (hSJ : ∀ z ∈ S, K.reflection (conjugation z) ∈ S)
    (hSU : ∀ z ∈ S, (U : 𝓔 →L[ℂ] 𝓔) z ∈ S)
    (hNS : complexifySubmodule N = S ⊔ S.map K.reflection.toLinearMap) :
    let A := (realSubmodule K).comap N.subtype
    let B := A.map V.toLinearMap
    let h := (A.principalAngles B 0 + A.principalAngles B 1) / 2
    let d := (A.principalAngles B 0 - A.principalAngles B 1) / 2
    LinearMap.det V.toLinearMap = 1 ∧
      2 * phasePower p.toReal h (max d (optimalPhase p.toReal h)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ N N p
          (LinearMap.id - V.toLinearMap) ^ p.toReal := by
  classical
  let A := (realSubmodule K).comap N.subtype
  let B := A.map V.toLinearMap
  let h := (A.principalAngles B 0 + A.principalAngles B 1) / 2
  let d := (A.principalAngles B 0 - A.principalAngles B 1) / 2
  let R := K.reflection
  have hCS (z) (hz : z ∈ S) : conjugation z ∈ S.map R.toLinearMap :=
    ⟨R (conjugation z), hSJ z hz, K.reflection_reflection _⟩
  have hCRS (z) (hz : z ∈ S.map R.toLinearMap) : conjugation z ∈ S := by
    obtain ⟨x, hx, rfl⟩ := hz
    change conjugation (R x) ∈ S
    rw [← hKC]
    exact hSJ x hx
  have hreal : N = realSubmodule (S ⊔ S.map R.toLinearMap) := by
    simpa only [realSubmodule_complexifySubmodule] using congrArg realSubmodule hNS
  have hrank := finrank_real_source_doubled_block K S hKC hSS hSJ
  rw [← hreal] at hrank
  have hSdim : Module.finrank ℂ S = 2 := by omega
  have hAdim : Module.finrank ℝ A = 2 := by
    rw [← Submodule.finrank_map_subtype_eq N A]
    change Module.finrank ℝ ((realSubmodule K).comap N.subtype |>.map N.subtype) = 2
    rw [Submodule.map_comap_subtype, hrank.2, hSdim]
  let : InnerProductSpace ℝ S := InnerProductSpace.rclikeToReal ℂ S
  obtain ⟨e, he⟩ := exists_real_doubled_block_isometry S _ N hSS hCS hCRS hNS
  let J : S →ₛₗ[starRingEnd ℂ] S :=
    (R.toLinearMap.comp (canonicalConjugation (E := E)).toLinearEquiv.toLinearMap).restrict hSJ
  have hJ (z : S) : (J z : 𝓔) = R (conjugation z) := rfl
  have hJinv : Function.Involutive J := by
    intro z
    apply Subtype.ext
    rw [hJ, hJ, ← hKC, K.reflection_reflection, conjugation_involutive]
  have hJiso : Isometry J := by
    apply AddMonoidHomClass.isometry_of_norm J
    intro z
    change ‖R (conjugation (z : 𝓔))‖ = ‖(z : 𝓔)‖
    rw [R.norm_map, conjugation.norm_map]
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_fixed_by_conjugation J hJiso hJinv 2 hSdim
  let T₀ := ((U : 𝓔 →L[ℂ] 𝓔).toLinearMap).restrict hSU
  let T₁ : S →ₗᵢ[ℂ] S :=
    { toLinearMap := T₀
      norm_map' := fun z => ContinuousLinearMap.norm_map_of_mem_unitary U.property z }
  let T := LinearIsometryEquiv.ofSurjective T₁
    (LinearMap.injective_iff_surjective.mp T₁.injective)
  have hT (z : S) : (T z : 𝓔) = (U : 𝓔 →L[ℂ] 𝓔) z := rfl
  have hUeq := complexify_realPartOperator hUC
  have hVe (z : S) : V (e z) = e (T z) := by
    apply Subtype.ext
    rw [hV, he, map_smul, he, hT, ← hUeq]
    exact congrArg (fun x : E => Real.sqrt 2 • x) (re_complexify _ _).symm
  have heinner (x y : S) : ⟪e x, e y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
    change ⟪e x, e y⟫_ℝ = ⟪x, y⟫_ℝ
    have hu := norm_add_sq_real (e x) (e y)
    rw [← map_add e, e.norm_map, e.norm_map, e.norm_map] at hu
    linarith [norm_add_sq_real x y]
  obtain ⟨c, hcre, _, hmatrix⟩ :=
    exists_orthonormalBasis_realify (fun x => e x) heinner 2 (by simpa using hNdim) b
  have hm := hmatrix T.toLinearMap V.toLinearMap hVe
  have hph (x : S) (t : ℝ) (hx : x ≠ 0) (ht : |t| ≤ Real.pi)
      (hTx : T x = Complex.exp ((t : ℂ) * Complex.I) • x) :
      t ∈ Set.Ioo 0 Real.pi := by
    exact principal_phase_pos_of_positive_gradient p.toReal g (by linarith) hg
      (U : 𝓔 →L[ℂ] 𝓔) (x : 𝓔) (fun h => hx (Subtype.ext h)) t ht
      ((hT x).symm.trans (congrArg Subtype.val hTx)) (Module.End.mem_eigenspace_iff.mp (hSg x.property))
  obtain ⟨Z, m, a, ha, ham, hmπ, hdiag⟩ := exists_ordered_phase_diagonalization T b hph
  let W : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨LinearMap.toMatrixOrthonormal b T.toLinearMap, T.toMatrix_mem_unitaryGroup b b⟩
  have hA (i : Fin 2) : c (Sum.inl i) ∈ A := by
    change ofReal ((c (Sum.inl i) : N) : E) ∈ K
    rw [hcre, he]
    have hfix : R (conjugation (b i : 𝓔)) = (b i : 𝓔) :=
      (hJ (b i)).symm.trans (congrArg Subtype.val (hb i))
    have hsum : R ((b i : 𝓔) + conjugation (b i : 𝓔)) =
        (b i : 𝓔) + conjugation (b i : 𝓔) := by
      have hr : R (b i : 𝓔) = conjugation (b i : 𝓔) :=
        (congrArg R hfix).symm.trans (K.reflection_reflection _)
      rw [map_add, hr, hfix, add_comm]
    have hre : ofReal (re (b i : 𝓔)) =
        (1 / 2 : ℂ) • ((b i : 𝓔) + conjugation (b i : 𝓔)) := by
      apply RealComplexification.ext <;> simp
      module
    rw [map_smul, ← coe_real_smul, hre]
    apply K.smul_mem
    apply K.smul_mem
    exact (K.reflection_eq_self_iff _).mp hsum
  let uvec (i : Fin 2) : A := ⟨c (Sum.inl i), hA i⟩
  have hu (i j : Fin 2) : ⟪uvec i, uvec j⟫_ℝ = if i = j then (1 : ℝ)^2 else 0 := by
    change ⟪c (Sum.inl i), c (Sum.inl j)⟫_ℝ = _
    simp [c.inner_eq_ite]
  obtain ⟨u, hu⟩ := OrthonormalBasis.exists_smul_eq_of_inner_eq_ite (by simpa using hAdim)
    uvec (fun _ => 1) hu
  have hBdim : Module.finrank ℝ B = 2 := (V.toLinearEquiv.finrank_map_eq A).trans hAdim
  let wvec (i : Fin 2) : B := ⟨V (u i : N), Submodule.mem_map_of_mem (u i).property⟩
  have hw (i j : Fin 2) : ⟪wvec i, wvec j⟫_ℝ = if i = j then (1 : ℝ)^2 else 0 := by
    change ⟪V (u i : N), V (u j : N)⟫_ℝ = _
    rw [V.inner_map_map]
    change ⟪u i, u j⟫_ℝ = _
    simp [u.inner_eq_ite]
  obtain ⟨w, hw⟩ := OrthonormalBasis.exists_smul_eq_of_inner_eq_ite (by simpa using hBdim)
    wvec (fun _ => 1) hw
  have hwV (i : Fin 2) : (w i : N) = V (u i : N) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, one_smul] using
      congrArg (fun x : B => (x : N)) (hw i).symm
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
    rw [← hC, overlap_singularValues_eq_cos_principalAngles A B 2 hAdim hBdim u w,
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
  refine ⟨?_, hcost.symm ▸ hbound⟩
  have hdet := (Matrix.det_of_mem_unitary W.property).2
  rw [Complex.star_def, Complex.mul_conj] at hdet
  have hdetReal : Complex.normSq (W : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by exact_mod_cast hdet
  rw [← LinearMap.det_toMatrix c.toBasis]
  change (LinearMap.toMatrixOrthonormal c V.toLinearMap).det = _
  rw [hm, Matrix.det_realify]
  exact hdetReal

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
