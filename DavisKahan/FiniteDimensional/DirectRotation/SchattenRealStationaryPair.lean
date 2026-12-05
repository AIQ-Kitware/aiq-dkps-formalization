/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.RealDoubledBlockIsometry
public import DavisKahan.FiniteDimensional.DirectRotation.RealComplexSourceCoordinates
public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealComplexPairCost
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
  have hph (x : S) (t : ℝ) (hx : x ≠ 0) (ht : |t| ≤ Real.pi)
      (hTx : T x = Complex.exp ((t : ℂ) * Complex.I) • x) :
      t ∈ Set.Ioo 0 Real.pi := by
    exact principal_phase_pos_of_positive_gradient p.toReal g (by linarith) hg
      (U : 𝓔 →L[ℂ] 𝓔) (x : 𝓔) (fun h => hx (Subtype.ext h)) t ht
      ((hT x).symm.trans (congrArg Subtype.val hTx)) (Module.End.mem_eigenspace_iff.mp (hSg x.property))
  have hA (i : Fin 2) : e (b i) ∈ A := by
    change ofReal (e (b i) : E) ∈ K
    rw [he]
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
  exact det_and_schatten_edge_bound_of_complex_coordinates p hp hp1 hp2 A hAdim hNdim
    V T e heinner hVe b hA hph

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
