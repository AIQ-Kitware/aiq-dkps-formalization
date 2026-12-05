/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import ForTauCeti.Analysis.InnerProductSpace.Projection.CosineSineFrame
public import TauCeti.Analysis.Matrix.SingularValues

/-! # Principal cosines in orthonormal coordinates -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open _root_.Matrix
open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem singularValues_toMatrix_of_orthonormal {m n : ℕ}
    (e : OrthonormalBasis (Fin m) ℝ E) (f : OrthonormalBasis (Fin n) ℝ F)
    (A : E →ₗ[ℝ] F) :
    (LinearMap.toMatrix e.toBasis f.toBasis A).toEuclideanLin.singularValues = A.singularValues := by
  have heq : (LinearMap.toMatrix e.toBasis f.toBasis A).toEuclideanLin =
      f.repr.toLinearMap ∘ₗ A ∘ₗ e.repr.symm.toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext
    intro i
    ext j
    simp [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, Matrix.mulVec_single,
      LinearMap.toMatrix_apply, e.repr_symm_single, f.repr_apply_apply]
  rw [heq]
  change ((f.repr : F →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∘ₗ
    (A ∘ₗ (e.repr.symm : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E))).singularValues = _
  rw [LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- In orthonormal bases of two subspaces, the singular values of the overlap
matrix are the principal cosines, in the opposite order to the angles. -/
theorem overlap_singularValues_eq_cos_principalAngles
    (K L : Submodule ℝ E) (n : ℕ) (hK : Module.finrank ℝ K = n) (hL : Module.finrank ℝ L = n)
    (u : OrthonormalBasis (Fin n) ℝ K) (w : OrthonormalBasis (Fin n) ℝ L) (i : Fin n) :
    (Matrix.of (fun j k => ⟪(u j : E), (w k : E)⟫_ℝ)).toEuclideanLin.singularValues i =
      Real.cos (K.principalAngles L (Fin.rev i)) := by
  let A : L →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap ∘ₗ L.subtype
  have hmatrix (u' : OrthonormalBasis (Fin n) ℝ K) (w' : OrthonormalBasis (Fin n) ℝ L) :
      LinearMap.toMatrix w'.toBasis u'.toBasis A =
        Matrix.of (fun j k => ⟪(u' j : E), (w' k : E)⟫_ℝ) := by
    ext j k
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, u'.repr_apply_apply]
    change ⟪(u' j : E), K.starProjection (w' k : E)⟫_ℝ = _
    rw [← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.mpr (u' j).property]
    rfl
  rw [← hmatrix, singularValues_toMatrix_of_orthonormal]
  obtain ⟨u', w', _, _, hproj, _, _, _, _⟩ :=
    K.exists_cosineSine_principalAngle_frame L (hK.trans hL.symm)
  let u₀ := u'.reindex (finCongr hL)
  let w₀ := w'.reindex (finCongr hL)
  let d := fun j : Fin n => Real.cos (K.principalAngles L j)
  have hdiag : LinearMap.toMatrix w₀.toBasis u₀.toBasis A = diagonal d := by
    have hA (k : Fin n) : A (w₀ k) = d k • u₀ k := by
      apply Subtype.ext
      change K.starProjection (w₀ k : E) = _
      simp only [u₀, w₀, OrthonormalBasis.reindex_apply, d, Submodule.coe_smul]
      have hv : (((finCongr hL).symm k : Fin (Module.finrank ℝ L)) : ℕ) = k := rfl
      simpa only [hv, RCLike.ofReal_real_eq_id, id_eq] using hproj ((finCongr hL).symm k)
    ext j k
    rw [LinearMap.toMatrix_apply, u₀.coe_toBasis_repr_apply]
    change u₀.repr (A (w₀ k)) j = _
    rw [hA, map_smul, u₀.repr_self]
    by_cases h : j = k <;> simp [h]
  have hnorm (j : Fin n) : ‖d j‖ = d j := by
    apply Real.norm_of_nonneg
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [K.principalAngles_nonneg L j, Real.pi_pos],
      K.principalAngles_le_pi_div_two L j⟩
  have hanti : Antitone fun k : Fin n => ‖d (Fin.revPerm k)‖ := by
    intro j k hjk
    change ‖d (Fin.rev k)‖ ≤ ‖d (Fin.rev j)‖
    rw [hnorm, hnorm]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (K.principalAngles_nonneg L (Fin.rev j))
      ((K.principalAngles_le_pi_div_two L (Fin.rev k)).trans (by linarith [Real.pi_pos]))
      (K.principalAngles_antitone L (Fin.rev_le_rev.mpr hjk))
  rw [← singularValues_toMatrix_of_orthonormal w₀ u₀, hdiag, toEuclideanLin_eq_toLin_orthonormal,
    singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ) d Fin.revPerm hanti, hnorm]
  rfl

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
