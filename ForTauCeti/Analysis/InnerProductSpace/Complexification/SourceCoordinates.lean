/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import ForTauCeti.Analysis.InnerProductSpace.Complexification.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.LinearAlgebra.Complex.Module

/-! # Complexification in coordinates adapted to a real source projection -/

public section

noncomputable section

namespace TauCeti.RealComplexification

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- An orthogonal complex structure exchanging a subspace and its orthogonal
complement identifies the ambient real space with that subspace's complexification.
The isometry sends `x + i y` to `x + J y` and intertwines multiplication by `i`
with `J`. -/
theorem exists_complexification_isometry_of_source
    (F : Submodule ℝ H) [F.HasOrthogonalProjection] (J : H →L[ℝ] H)
    (hJstar : star J = -J) (hJsq : J * J = -1)
    (hPJ : F.starProjection * J = J * (1 - F.starProjection)) :
    ∃ e : RealComplexification F ≃ₗᵢ[ℝ] H,
      (∀ z : RealComplexification F, e z = ((re z : F) : H) + J ((im z : F) : H)) ∧
      (∀ z : RealComplexification F, e (Complex.I • z) = J (e z)) := by
  let P := F.starProjection
  have hJ₂ (x : H) : J (J x) = -x := congrArg (fun A : H →L[ℝ] H => A x) hJsq
  have hPJx (x : H) : P (J x) = J (x - P x) :=
    congrArg (fun A : H →L[ℝ] H => A x) hPJ
  have hJnorm (x : H) : ‖J x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left J x
    rw [← ContinuousLinearMap.star_eq_adjoint, hJstar] at h
    change ‖J x‖ ^ 2 = RCLike.re ⟪-J (J x), x⟫_ℝ at h
    simpa only [hJ₂, neg_neg, RCLike.re_to_real,
      real_inner_self_eq_norm_sq] using h
  have horth (x y : F) : ⟪(x : H), J (y : H)⟫_ℝ = 0 := by
    have hx : P (x : H) = x := F.starProjection_eq_self_iff.mpr x.property
    have hy : P (y : H) = y := F.starProjection_eq_self_iff.mpr y.property
    calc
      _ = ⟪P (x : H), J (y : H)⟫_ℝ := by rw [hx]
      _ = ⟪(x : H), P (J (y : H))⟫_ℝ := F.inner_starProjection_left_eq_right _ _
      _ = 0 := by rw [hPJx, hy, sub_self, map_zero, inner_zero_right]
  let f : RealComplexification F →ₗᵢ[ℝ] H :=
    { toFun := fun z => ((re z : F) : H) + J ((im z : F) : H)
      map_add' := fun x y => by simp only [re_add, im_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun r z => by
        change ((re (r • z) : F) : H) + J ((im (r • z) : F) : H) =
          r • (((re z : F) : H) + J ((im z : F) : H))
        rw [← coe_real_smul, re_complex_smul, im_complex_smul]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, zero_add,
          Submodule.coe_smul, map_smul, smul_add]
      norm_map' := fun z => by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖((re z : F) : H) + J ((im z : F) : H)‖ ^ 2 = ‖z‖ ^ 2
        rw [norm_add_sq_real, horth, hJnorm, norm_sq]
        simp only [mul_zero, add_zero, Submodule.norm_coe] }
  have hf : Function.Surjective f := by
    intro x
    have hpx : P x ∈ F := by
      change (F.orthogonalProjectionOnto x : H) ∈ F
      exact (F.orthogonalProjectionOnto x).property
    have hyp : P (x - P x) = 0 := by
      rw [map_sub, F.starProjection_eq_self_iff.mpr hpx, sub_self]
    have hiy : -J (x - P x) ∈ F := by
      apply F.starProjection_eq_self_iff.mp
      change P (-J (x - P x)) = _
      rw [map_neg, hPJx, hyp, sub_zero]
    refine ⟨RealComplexification.mk ⟨P x, hpx⟩ ⟨-J (x - P x), hiy⟩, ?_⟩
    change P x + J (-J (x - P x)) = x
    rw [map_neg, hJ₂, neg_neg]
    abel
  refine ⟨LinearIsometryEquiv.ofSurjective f hf, fun _ => rfl, ?_⟩
  intro z
  change ((re (Complex.I • z) : F) : H) + J ((im (Complex.I • z) : F) : H) =
    J (((re z : F) : H) + J ((im z : F) : H))
  rw [map_add, hJ₂]
  simp only [re_complex_smul, im_complex_smul, Complex.I_re, Complex.I_im, zero_smul,
    one_smul, zero_sub, add_zero, Submodule.coe_neg]
  exact add_comm _ _

omit [CompleteSpace H] in
/-- A map commuting with the real complex structure acts complex linearly
in source-adapted complexification coordinates. -/
theorem exists_complex_map_in_source_coordinates
    (F : Submodule ℝ H) (J : H →L[ℝ] H) (e : RealComplexification F ≃ₗᵢ[ℝ] H)
    (he : ∀ z : RealComplexification F, e (Complex.I • z) = J (e z))
    (T : H →ₗ[ℝ] H) (hT : ∀ x, T (J x) = J (T x)) :
    ∃ V : RealComplexification F →ₗ[ℂ] RealComplexification F, ∀ z, e (V z) = T (e z) := by
  let A := e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap
  have hA (z : RealComplexification F) : e (A z) = T (e z) := e.apply_symm_apply _
  have hI (z : RealComplexification F) : A (Complex.I • z) = Complex.I • A z := by
    apply e.injective
    rw [hA, he, he, hA, hT]
  exact ⟨A.complexOfMapISmul hI, by simpa only [LinearMap.coe_complexOfMapISmul] using hA⟩

end TauCeti.RealComplexification
