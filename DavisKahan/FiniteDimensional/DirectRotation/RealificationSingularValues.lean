/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.Realify
public import ForTauCeti.Analysis.InnerProductSpace.NormalCharpolyCost

/-! # Singular values under matrix realification -/

public section

noncomputable section

namespace Matrix

/-- Summing a function of the singular values of a diagonal matrix is independent of
the order of its diagonal entries. -/
theorem sum_singularValues_toEuclideanLin_diagonal {ι 𝕜 M : Type*} [Fintype ι]
    [DecidableEq ι] [RCLike 𝕜] [AddCommMonoid M] (d : ι → 𝕜) (f : ℝ → M) :
    ∑ i : Fin (Fintype.card ι), f ((toEuclideanLin (diagonal d)).singularValues i) =
      ∑ j : ι, f ‖d j‖ := by
  let e := (Fintype.equivFin ι).symm
  let π := (Tuple.sortDesc fun k => ‖d (e k)‖).trans e
  have hπ : Antitone fun k => ‖d (π k)‖ :=
    Tuple.antitone_sortDesc (fun k => ‖d (e k)‖)
  trans ∑ k : Fin (Fintype.card ι), f ‖d (π k)‖
  · apply Finset.sum_congr rfl
    intro k _
    rw [toEuclideanLin_eq_toLin_orthonormal,
      singularValues_toLin_diagonal (EuclideanSpace.basisFun ι 𝕜) d π hπ]
  · exact Equiv.sum_comp π (fun j => f ‖d j‖)

/-- The singular values of the realification of a complex square matrix are the
singular values of the original matrix, each counted twice. The singular value
factorization realifies to an orthogonal factorization with a doubled diagonal. -/
theorem sum_singularValues_toEuclideanLin_realify {n : ℕ} {M : Type*} [AddCommMonoid M]
    (A : Matrix (Fin n) (Fin n) ℂ) (f : ℝ → M) :
    ∑ i : Fin (Fintype.card (Fin n ⊕ Fin n)),
        f ((toEuclideanLin A.realify).singularValues i) =
      (∑ i : Fin n, f ((toEuclideanLin A).singularValues i)) +
        ∑ i : Fin n, f ((toEuclideanLin A).singularValues i) := by
  obtain ⟨U, V, hA⟩ := exists_unitary_mul_diagonal_mul_unitary A
  let d (i : Fin n) := (toEuclideanLin A).singularValues i
  let Ur : unitaryGroup (Fin n ⊕ Fin n) ℝ :=
    ⟨(U : Matrix (Fin n) (Fin n) ℂ).realify, realify_mem_orthogonalGroup_iff.mpr U.property⟩
  let Vr : unitaryGroup (Fin n ⊕ Fin n) ℝ :=
    ⟨(V : Matrix (Fin n) (Fin n) ℂ).realify, realify_mem_orthogonalGroup_iff.mpr V.property⟩
  have hD : (diagonal fun i => (d i : ℂ)).realify = diagonal (Sum.elim d d) := by
    rw [← fromBlocks_diagonal]
    ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h]
  have hAr : A.realify = (Ur : Matrix _ _ ℝ) * diagonal (Sum.elim d d) * (Vr : Matrix _ _ ℝ) := by
    have hr := congrArg Matrix.realify hA
    change A.realify = ((U : Matrix _ _ ℂ) * diagonal (fun i => (d i : ℂ)) *
      (V : Matrix _ _ ℂ)).realify at hr
    rw [realify_mul, realify_mul, hD] at hr
    exact hr
  rw [hAr, singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul,
    sum_singularValues_toEuclideanLin_diagonal, Fintype.sum_sum_type]
  have hd (i : Fin n) : ‖d i‖ = d i :=
    Real.norm_of_nonneg ((toEuclideanLin A).singularValues_nonneg i)
  simp only [Sum.elim_inl, Sum.elim_inr, hd, d]

/-- A realified unitary has the displacement chords of its complex characteristic
roots, each counted twice. The penalty can take any value at zero. -/
theorem sum_displacement_singularValues_realify_unitary {n : ℕ} {M : Type*} [AddCommMonoid M]
    (U : unitaryGroup (Fin n) ℂ) (f : ℝ → M) :
    let A := (U : Matrix (Fin n) (Fin n) ℂ)
    (∑ i : Fin (Fintype.card (Fin n ⊕ Fin n)),
      f ((LinearMap.id - A.realify.toEuclideanLin).singularValues i)) =
      (A.charpoly.roots.map (fun z => f ‖1 - z‖)).sum +
        (A.charpoly.roots.map (fun z => f ‖1 - z‖)).sum := by
  let A := (U : Matrix (Fin n) (Fin n) ℂ)
  have : IsStarNormal A := ⟨U.property.1.trans U.property.2.symm⟩
  have hsub : (1 - A).realify = 1 - A.realify := by
    have h := map_sub (realifyAlgHom (Fin n) ℂ) 1 A
    simpa only [realifyAlgHom_apply, realify_one] using h
  have hcost := TauCeti.sum_displacement_singularValues_eq_roots_of_isStarNormal A.toEuclideanLin f
  rw [finrank_euclideanSpace, Fintype.card_fin] at hcost
  have hc : A.toEuclideanLin.charpoly = A.charpoly := by
    rw [toEuclideanLin_eq_toLin_orthonormal, charpoly_toLin]
  rw [hc] at hcost
  have hsv := sum_singularValues_toEuclideanLin_realify (1 - A) f
  rw [hsub] at hsv
  have hl : (1 - A).toEuclideanLin = LinearMap.id - A.toEuclideanLin := by simp
  have hr : (1 - A.realify).toEuclideanLin = LinearMap.id - A.realify.toEuclideanLin := by simp
  rw [hl, hr, hcost] at hsv
  exact hsv

end Matrix
