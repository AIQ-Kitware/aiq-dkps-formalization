/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.RealBlockDescent

/-! # Real coordinates on an orthogonal pair of conjugate complex blocks -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open TauCeti.RealComplexification
open TauCeti.DavisKahan.Foundation.RealComplexification
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "𝓔" => RealComplexification E

/-- An orthogonal complex block and its conjugate descend to the underlying
real space of either half. The real coordinate is scaled by `√2` because
the two conjugate summands have equal norms. -/
theorem exists_real_doubled_block_isometry
    (S T : Submodule ℂ 𝓔) (N : Submodule ℝ E)
    (hST : S.IsOrtho T) (hCS : ∀ z ∈ S, conjugation z ∈ T)
    (hCT : ∀ z ∈ T, conjugation z ∈ S)
    (hN : complexifySubmodule N = S ⊔ T) :
    let : InnerProductSpace ℝ S := InnerProductSpace.rclikeToReal ℂ S
    ∃ e : S ≃ₗᵢ[ℝ] N, ∀ z : S, (e z : E) = Real.sqrt 2 • re (z : 𝓔) := by
  let : InnerProductSpace ℝ S := InnerProductSpace.rclikeToReal ℂ S
  have hre (z : S) : re (z : 𝓔) ∈ N := by
    have hz : (z : 𝓔) ∈ complexifySubmodule N := hN ▸
      (show (z : 𝓔) ∈ S ⊔ T from (show S ≤ S ⊔ T from le_sup_left) z.property)
    exact (mem_complexifySubmodule.mp hz).1
  let f : S →ₗ[ℝ] N :=
    { toFun := fun z => ⟨Real.sqrt 2 • re (z : 𝓔), N.smul_mem _ (hre z)⟩
      map_add' := fun x y => Subtype.ext (by simp [smul_add])
      map_smul' := fun r z => Subtype.ext (by
        change Real.sqrt 2 • re (r • (z : 𝓔)) = r • (Real.sqrt 2 • re (z : 𝓔))
        rw [← coe_real_smul]
        simp only [re_complex_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
        rw [smul_comm]) }
  have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hnorm (z : S) : ‖f z‖ = ‖z‖ := by
    have hsum : (z : 𝓔) + conjugation z = (2 : ℂ) • ofReal (re (z : 𝓔)) := by
      apply RealComplexification.ext <;> simp [two_smul]
    have ho : ⟪(z : 𝓔), conjugation z⟫_ℂ = 0 :=
      (Submodule.isOrtho_iff_inner_eq.mp hST) (z : 𝓔) z.property _ (hCS _ z.property)
    have hsq := norm_add_sq (𝕜 := ℂ) (z : 𝓔) (conjugation z)
    rw [hsum, norm_smul, ofReal.norm_map, ho] at hsq
    have hc : ‖conjugation (z : 𝓔)‖ = ‖(z : 𝓔)‖ := conjugation.norm_map _
    rw [hc] at hsq
    simp only [RCLike.zero_re, mul_zero, add_zero, Complex.norm_ofNat] at hsq
    change ‖Real.sqrt (2 : ℝ) • re (z : 𝓔)‖ = ‖(z : 𝓔)‖
    rw [norm_smul, Real.norm_of_nonneg hsqrt.le, ← sq_eq_sq₀ (by positivity) (norm_nonneg _),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  let F : S →ₗᵢ[ℝ] N := { toLinearMap := f, norm_map' := hnorm }
  have hf : Function.Surjective F := by
    intro x
    have hx : ofReal (x : E) ∈ S ⊔ T := by
      rw [← hN]
      exact mem_complexifySubmodule.mpr (by simp [x.property, N.zero_mem])
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hx
    have hconj : conjugation z + conjugation w = z + w := by
      have he := congrArg (fun v : 𝓔 => conjugation v) hzw
      simp only [map_add, conjugation_ofReal] at he
      exact he.trans hzw.symm
    have h_eq : conjugation z = w := by
      have hmem : conjugation z - w ∈ S ⊓ T := by
        refine ⟨?_, T.sub_mem (hCS z hz) hw⟩
        have he : conjugation z - w = z - conjugation w := by
          rw [sub_eq_sub_iff_add_eq_add]
          simpa only [add_comm (conjugation z), add_comm z] using hconj
        rw [he]
        exact S.sub_mem hz (hCT w hw)
      rw [hST.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hmem
    have hr : (2 : ℝ) • re z = (x : E) := by
      have he := congrArg re hzw
      simpa only [re_add, ← h_eq, show re (conjugation z) = re z from rfl, re_ofReal, two_smul] using he
    refine ⟨⟨(Real.sqrt (2 : ℝ) : ℂ) • z, S.smul_mem _ hz⟩, Subtype.ext ?_⟩
    change Real.sqrt (2 : ℝ) • re ((Real.sqrt (2 : ℝ) : ℂ) • z) = _
    simp only [re_complex_smul, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero,
      smul_smul, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hr]
  exact ⟨LinearIsometryEquiv.ofSurjective F hf, fun _ => rfl⟩

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
