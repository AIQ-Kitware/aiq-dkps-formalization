/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
public import DavisKahan.Sources.DavisKahan1970.Section8.Theorem81EigenvalueSource
public import ForTauCeti.Analysis.OperatorIdeal.ApproximationNumber.PrescribedSequence

/-! Compression and block dimensions for the finite clauses of Theorem 8.1. -/

public section

open TauCeti.DavisKahan.Angle

namespace TauCeti
namespace DavisKahan1970
namespace Section8

open scoped InnerProductSpace
open TauCeti.DavisKahan
open TauCeti.DavisKahan.Sylvester
open Module (finrank)
attribute [local instance] Submodule.completeSpace_coe_of_hasOrthogonalProjection

noncomputable section

universe u

/-! ### The blocks on their own spaces -/

section Blocks

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type u} [NormedAddCommGroup G]
  [InnerProductSpace 𝕜 G] [CompleteSpace G]

omit [CompleteSpace G] in
/-- Extending a compression by zero and reading it on the ambient space is
conjugation by the orthogonal projection. -/
theorem subtypeL_comp_compressOperator_comp_orthogonalProjectionOnto
    (U : Submodule 𝕜 G) [U.HasOrthogonalProjection] (T : G →L[𝕜] G) :
    U.subtypeL ∘L compressOperator U T ∘L U.orthogonalProjectionOnto =
      U.starProjection ∘L T ∘L U.starProjection :=
  rfl

/-- **`A₁ − α`, on `Pᗮ` itself.**  This is the operator whose ordered
eigenvalues Davis and Kahan write `α_k`. -/
def upperBlockCompression (A : G →L[𝕜] G) (P : Submodule 𝕜 G)
    [P.HasOrthogonalProjection] (alpha : ℝ) :
    (Pᗮ : Submodule 𝕜 G) →L[𝕜] (Pᗮ : Submodule 𝕜 G) :=
  compressOperator Pᗮ (upperBlockShift A P alpha)

/-- **`(α + δ) − A₀`, on `P` itself.** -/
def lowerBlockCompression (A : G →L[𝕜] G) (P : Submodule 𝕜 G)
    [P.HasOrthogonalProjection] (alpha delta : ℝ) :
    (P : Submodule 𝕜 G) →L[𝕜] (P : Submodule 𝕜 G) :=
  compressOperator P (lowerBlockShift A P alpha delta)

omit [CompleteSpace G] in
/-- The ambient upper block is its own compression extended by zero. -/
theorem subtypeL_comp_upperBlockCompression (A : G →L[𝕜] G) (P : Submodule 𝕜 G)
    [P.HasOrthogonalProjection] (alpha : ℝ) :
    Pᗮ.subtypeL ∘L upperBlockCompression A P alpha ∘L Pᗮ.orthogonalProjectionOnto =
      upperBlockShift A P alpha := by
  rw [upperBlockCompression, subtypeL_comp_compressOperator_comp_orthogonalProjectionOnto,
    upperBlockShift]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [Submodule.starProjection_eq_self_iff.mpr (Pᗮ.starProjection_apply_mem x),
    Submodule.starProjection_eq_self_iff.mpr (Pᗮ.starProjection_apply_mem _)]

omit [CompleteSpace G] in
/-- The ambient lower block is its own compression extended by zero. -/
theorem subtypeL_comp_lowerBlockCompression (A : G →L[𝕜] G) (P : Submodule 𝕜 G)
    [P.HasOrthogonalProjection] (alpha delta : ℝ) :
    P.subtypeL ∘L lowerBlockCompression A P alpha delta ∘L P.orthogonalProjectionOnto =
      lowerBlockShift A P alpha delta := by
  rw [lowerBlockCompression, subtypeL_comp_compressOperator_comp_orthogonalProjectionOnto,
    lowerBlockShift]
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem x),
    Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)]

omit [CompleteSpace G] in
/-- **Extending by zero moves no approximation number**, so every estimate the
ambient development proves about `upperBlockShift` is an estimate about the
block. -/
theorem approximationNumber_upperBlockCompression (A : G →L[𝕜] G) (P : Submodule 𝕜 G)
    [P.HasOrthogonalProjection] (alpha : ℝ) (n : ℕ) :
    ((upperBlockCompression A P alpha).singularValue n : ℝ) =
      ((upperBlockShift A P alpha).singularValue n : ℝ) := by
  rw [← subtypeL_comp_upperBlockCompression A P alpha,
    ApproximationNumber.approximationNumber_subtypeL_comp_comp_orthogonalProjectionOnto]

omit [CompleteSpace G] in
/-- The lower block's approximation numbers, likewise. -/
theorem approximationNumber_lowerBlockCompression (A : G →L[𝕜] G) (P : Submodule 𝕜 G)
    [P.HasOrthogonalProjection] (alpha delta : ℝ) (n : ℕ) :
    ((lowerBlockCompression A P alpha delta).singularValue n : ℝ) =
      ((lowerBlockShift A P alpha delta).singularValue n : ℝ) := by
  rw [← subtypeL_comp_lowerBlockCompression A P alpha delta,
    ApproximationNumber.approximationNumber_subtypeL_comp_comp_orthogonalProjectionOnto]

/-- The compression of a nonnegative ambient operator is nonnegative on the
subspace: its quadratic form on `U` is the ambient form restricted. -/
theorem nonneg_compressOperator_of_nonneg {T : G →L[𝕜] G}
    (hT : (0 : G →L[𝕜] G) ≤ T) (U : Submodule 𝕜 G) [U.HasOrthogonalProjection] :
    (0 : U →L[𝕜] U) ≤ compressOperator U T := by
  have : CompleteSpace U :=
    (Submodule.isComplete_coe_of_hasOrthogonalProjection U).completeSpace_coe
  have hTpos := (ContinuousLinearMap.nonneg_iff_isPositive).mp hT
  refine (ContinuousLinearMap.nonneg_iff_isPositive).mpr
    (ContinuousLinearMap.isPositive_def'.mpr
      ⟨isSelfAdjoint_compressOperator hTpos.isSelfAdjoint U, fun x => ?_⟩)
  have hcoe : ((compressOperator U T x : U) : G) = U.starProjection (T (x : G)) := rfl
  have hval : ⟪((compressOperator U T x : U) : G), (x : G)⟫_𝕜 = ⟪T (x : G), (x : G)⟫_𝕜 := by
    rw [hcoe, Submodule.inner_starProjection_left_eq_right U,
      Submodule.starProjection_eq_self_iff.mpr x.2]
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, Submodule.coe_inner, hval]
  exact hTpos.2 (x : G)

/-- **`A₁ − α` is symmetric on `Pᗮ`.** -/
theorem isSymmetric_upperBlockCompression {A : G →L[𝕜] G} (hA : IsSelfAdjoint A)
    (P : Submodule 𝕜 G) [P.HasOrthogonalProjection] (alpha : ℝ) :
    ((upperBlockCompression A P alpha :
      (Pᗮ : Submodule 𝕜 G) →L[𝕜] (Pᗮ : Submodule 𝕜 G)) :
        (Pᗮ : Submodule 𝕜 G) →ₗ[𝕜] (Pᗮ : Submodule 𝕜 G)).IsSymmetric :=
  (isSelfAdjoint_compressOperator
    (upperBlockShift_isSelfAdjoint A P alpha hA) Pᗮ).isSymmetric

/-- **`(α + δ) − A₀` is symmetric on `P`.** -/
theorem isSymmetric_lowerBlockCompression {A : G →L[𝕜] G} (hA : IsSelfAdjoint A)
    (P : Submodule 𝕜 G) [P.HasOrthogonalProjection] (alpha delta : ℝ) :
    ((lowerBlockCompression A P alpha delta :
      (P : Submodule 𝕜 G) →L[𝕜] (P : Submodule 𝕜 G)) :
        (P : Submodule 𝕜 G) →ₗ[𝕜] (P : Submodule 𝕜 G)).IsSymmetric :=
  (isSelfAdjoint_compressOperator
    (lowerBlockShift_isSelfAdjoint A P alpha delta hA) P).isSymmetric

/-- **The upper block's approximation numbers are its ordered eigenvalues.**
Stated on `upperBlockCompression` so that the subspace's normed-space instances
are fixed once here rather than at every call site. -/
theorem approximationNumber_upperBlockCompression_eq_eigenvalues [FiniteDimensional 𝕜 G]
    {A : G →L[𝕜] G} (hA : IsSelfAdjoint A) (P : Submodule 𝕜 G)
    [P.HasOrthogonalProjection] (alpha : ℝ)
    (hnn : (0 : G →L[𝕜] G) ≤ upperBlockShift A P alpha)
    (i : Fin (finrank 𝕜 (Pᗮ : Submodule 𝕜 G))) :
    ((upperBlockCompression A P alpha).singularValue (i : ℕ) : ℝ)
      = (isSymmetric_upperBlockCompression hA P alpha).eigenvalues rfl i :=
  approximationNumber_eq_eigenvalues_of_isPositive
    (isPositive_toLinearMap_of_nonneg (nonneg_compressOperator_of_nonneg hnn Pᗮ)) i

/-- **The lower block's approximation numbers are its ordered eigenvalues.** -/
theorem approximationNumber_lowerBlockCompression_eq_eigenvalues [FiniteDimensional 𝕜 G]
    {A : G →L[𝕜] G} (hA : IsSelfAdjoint A) (P : Submodule 𝕜 G)
    [P.HasOrthogonalProjection] (alpha delta : ℝ)
    (hnn : (0 : G →L[𝕜] G) ≤ lowerBlockShift A P alpha delta)
    (i : Fin (finrank 𝕜 (P : Submodule 𝕜 G))) :
    ((lowerBlockCompression A P alpha delta).singularValue (i : ℕ) : ℝ)
      = (isSymmetric_lowerBlockCompression hA P alpha delta).eigenvalues rfl i :=
  approximationNumber_eq_eigenvalues_of_isPositive
    (isPositive_toLinearMap_of_nonneg (nonneg_compressOperator_of_nonneg hnn P)) i

end Blocks

/-! ### The two blocks have the same dimension

`A₁` lives on `Pᗮ` and `Λ₁` on `Qᗮ`, so the printed inequality `α_k ≤ ‖C₁‖² λ_k`
only names both lists if the two block dimensions agree.  They do, and Theorem
8.1's own conclusion is what says so: it puts the projection gap strictly inside
the quarter turn, which is acuteness, which is injectivity of each projection on
the other subspace in both directions. -/

section Dimension

variable {𝕜 : Type*} [RCLike 𝕜] {G : Type u} [NormedAddCommGroup G]
  [InnerProductSpace 𝕜 G] [CompleteSpace G] [FiniteDimensional 𝕜 G]

omit [CompleteSpace G] in
/-- Half of the dimension comparison: if `P_V` is injective on `U` then `U` is no
bigger than `V`. -/
theorem finrank_le_finrank_of_isTransverse {U V : Submodule 𝕜 G}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (h : ∀ x ∈ U, V.starProjection x = 0 → x = 0) :
    finrank 𝕜 U ≤ finrank 𝕜 V := by
  have hdisj : Disjoint U Vᗮ := by
    rw [Submodule.disjoint_def]
    intro x hx hxperp
    exact h x hx ((Submodule.starProjection_apply_eq_zero_iff V).mpr hxperp)
  have hle := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  have hdim := Submodule.finrank_add_finrank_orthogonal V
  omega

omit [CompleteSpace G] in
/-- **An acute pair has equal dimension.** -/
theorem finrank_eq_of_isAcute {U V : Submodule 𝕜 G}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : Submodule.IsAcute U V) :
    finrank 𝕜 U = finrank 𝕜 V :=
  le_antisymm (finrank_le_finrank_of_isTransverse fun _ hx hz =>
    h.injOn_left hx U.zero_mem (hz.trans (map_zero V.starProjection).symm))
    (finrank_le_finrank_of_isTransverse fun _ hy hz =>
      h.injOn_right hy V.zero_mem (hz.trans (map_zero U.starProjection).symm))

omit [CompleteSpace G] in
/-- **An acute pair's complements have equal dimension**, which is what parts
(ii) and (iii) need: `A₁` is read on `Pᗮ` and `Λ₁` on `Qᗮ`. -/
theorem finrank_orthogonal_eq_of_isAcute {U V : Submodule 𝕜 G}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : Submodule.IsAcute U V) :
    finrank 𝕜 (Uᗮ : Submodule 𝕜 G) = finrank 𝕜 (Vᗮ : Submodule 𝕜 G) := by
  have hU := Submodule.finrank_add_finrank_orthogonal (𝕜 := 𝕜) (K := U)
  have hV := Submodule.finrank_add_finrank_orthogonal (𝕜 := 𝕜) (K := V)
  have := finrank_eq_of_isAcute h
  omega

omit [CompleteSpace G] [FiniteDimensional 𝕜 G] in
/-- The Theorem 8.1 conclusion's quarter-acute clause is acuteness. -/
theorem isAcute_of_isQuarterAcute {U V : Submodule 𝕜 G}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (h : DavisKahan.IsQuarterAcute U V) : Submodule.IsAcute U V := by
  refine Submodule.IsAcute.of_projectionGap_lt_one _ _ (lt_of_lt_of_le h ?_)
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

end Dimension

/-! ### Restricting a weak majorization to a smaller index set

Parts (ii) and (iii) are proved at the ambient dimension.  The block sequences
are the ambient ones read on the first `finrank Pᗮ` indices, and a weak
majorization restricts to an initial segment: the prefix sums agree below the
cut, and above it the block's prefix sum is the ambient one at the cut. -/

section Restriction

open FiniteVector

/-- Prefix sums of a restricted vector are prefix sums of the original, at the
truncated cut. -/
theorem prefixSum_comp_castLE {N n : ℕ} (h : n ≤ N) (x : Fin N → ℝ) (k : ℕ) :
    prefixSum k (fun i : Fin n => x (Fin.castLE h i)) = prefixSum (min k n) x := by
  classical
  have hmap : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map (Fin.castLEEmb h)
      = Finset.univ.filter (fun j : Fin N => (j : ℕ) < min k n) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castLEEmb_apply, lt_min_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨hk, hn⟩
      exact ⟨⟨(j : ℕ), hn⟩, hk, Fin.ext rfl⟩
  rw [prefixSum_def, prefixSum_def, ← hmap, Finset.sum_map]
  rfl

/-- **A weak majorization restricts to an initial segment of the indices.** -/
theorem weaklyMajorized_comp_castLE {N n : ℕ} (h : n ≤ N) {x y : Fin N → ℝ}
    (hxy : IsWeaklyMajorizedBy x y) :
    IsWeaklyMajorizedBy (fun i : Fin n => x (Fin.castLE h i))
      (fun i : Fin n => y (Fin.castLE h i)) where
  antitone_left := fun _ _ hab => hxy.antitone_left (by exact hab)
  antitone_right := fun _ _ hab => hxy.antitone_right (by exact hab)
  nonneg_left := fun i => hxy.nonneg_left _
  nonneg_right := fun i => hxy.nonneg_right _
  prefixSum_le := fun k => by
    calc
      prefixSum k (fun i : Fin n => x (Fin.castLE h i)) = prefixSum (min k n) x :=
        prefixSum_comp_castLE h x k
      _ ≤ prefixSum (min k n) y := hxy.prefixSum_le (min k n)
      _ = prefixSum k (fun i : Fin n => y (Fin.castLE h i)) :=
        (prefixSum_comp_castLE h y k).symm

end Restriction

/-! ### Parts (ii) and (iii) on the block eigenvalue lists, over `ℂ` -/

section Complex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The branch `Q` of Theorem 8.1, named once. -/
abbrev branch (A K : H →L[ℂ] H) (alpha : ℝ) (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K) :
    Submodule ℂ H :=
  canonicalLowBranch (A + K)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hA.add hK)) alpha

/-- **The two blocks of Theorem 8.1 have the same dimension.**

`A₁` is read on `Pᗮ` and `Λ₁` on `Qᗮ`, and the printed inequality names both
lists at the same index.  Theorem 8.1's own conclusion supplies the equality:
the branch is strictly inside the quarter turn, hence acute. -/
theorem theorem8_1_finrank_orthogonal_branch_eq [FiniteDimensional ℂ H]
    (A K : H →L[ℂ] H) (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    finrank ℂ (Pᗮ : Submodule ℂ H)
      = finrank ℂ ((branch A K alpha hA hK)ᗮ : Submodule ℂ H) :=
  finrank_orthogonal_eq_of_isAcute (isAcute_of_isQuarterAcute
    (theorem8_1_canonicalBranch (A := A) (H := K) (P := P) (alpha := alpha)
      (delta := delta) hdelta hA hK hAP hPlow hPhigh hKP hKPperp).quarter_acute)

/-- **The branches of Theorem 8.1 have the same dimension**, the form parts (ii)
and (iii) need for the lower block. -/
theorem theorem8_1_finrank_branch_eq [FiniteDimensional ℂ H]
    (A K : H →L[ℂ] H) (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, RCLike.re ⟪A x, x⟫_ℂ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_ℂ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    finrank ℂ (P : Submodule ℂ H) = finrank ℂ (branch A K alpha hA hK) :=
  finrank_eq_of_isAcute (isAcute_of_isQuarterAcute
    (theorem8_1_canonicalBranch (A := A) (H := K) (P := P) (alpha := alpha)
      (delta := delta) hdelta hA hK hAP hPlow hPhigh hKP hKPperp).quarter_acute)

end Complex

section Real

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (A K : E →L[ℝ] E) (P : Submodule ℝ E)

/-- **The two blocks of Theorem 8.1 have the same dimension**, over `ℝ`.

The gap is unchanged by complexification and the real branch is the descent of
the complex one, so the complex quarter-acute conclusion transfers verbatim. -/
theorem theorem8_1_isAcute_branch_real [P.HasOrthogonalProjection]
    {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    DavisKahan.IsQuarterAcute P
      (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp) := by
  have hAc : IsSelfAdjoint (RealComplexification.complexify A) :=
    (RealComplexification.complexify_isSelfAdjoint_iff A).2 hA
  have hKc : IsSelfAdjoint (RealComplexification.complexify K) :=
    (RealComplexification.complexify_isSelfAdjoint_iff K).2 hK
  have key : ∀ (Qc : Submodule ℂ (RealComplexification E)) [Qc.HasOrthogonalProjection],
      Qc = canonicalLowBranch (RealComplexification.complexify A +
            RealComplexification.complexify K)
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hAc.add hKc)) alpha →
      Submodule.projectionGap
          (Foundation.RealComplexification.complexifySubmodule P) Qc <
        Real.sqrt 2 / 2 := by
    rintro Qc _ rfl
    exact (theorem8_1_canonicalBranch_complexified A K P hdelta hA hK hAP hPlow
      hPhigh hKP hKPperp).quarter_acute
  have h := key (Foundation.RealComplexification.complexifySubmodule
      (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp))
    (complexifySubmodule_canonicalLowBranchReal A K P hdelta hA hK hAP hPlow
      hPhigh hKP hKPperp)
  rwa [DavisKahan.Foundation.RealComplexification.subspaceGap_complexifySubmodule] at h

/-- The upper blocks' dimensions agree, over `ℝ`. -/
theorem theorem8_1_finrank_orthogonal_branch_eq_real [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    finrank ℝ (Pᗮ : Submodule ℝ E)
      = finrank ℝ ((canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP
          hKPperp)ᗮ : Submodule ℝ E) :=
  finrank_orthogonal_eq_of_isAcute (isAcute_of_isQuarterAcute
    (theorem8_1_isAcute_branch_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp))

/-- The lower blocks' dimensions agree, over `ℝ`. -/
theorem theorem8_1_finrank_branch_eq_real [FiniteDimensional ℝ E]
    [P.HasOrthogonalProjection] {alpha delta : ℝ} (hdelta : 0 < delta)
    (hA : IsSelfAdjoint A) (hK : IsSelfAdjoint K)
    (hAP : ∀ x ∈ P, A x ∈ P)
    (hPlow : ∀ x ∈ P, ⟪A x, x⟫_ℝ ≤ alpha * ‖x‖ ^ 2)
    (hPhigh : ∀ x ∈ Pᗮ, (alpha + delta) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hKP : ∀ x ∈ P, K x ∈ Pᗮ) (hKPperp : ∀ x ∈ Pᗮ, K x ∈ P) :
    finrank ℝ (P : Submodule ℝ E)
      = finrank ℝ (canonicalLowBranchReal A K P hdelta hA hK hAP hPlow hPhigh hKP
          hKPperp) :=
  finrank_eq_of_isAcute (isAcute_of_isQuarterAcute
    (theorem8_1_isAcute_branch_real A K P hdelta hA hK hAP hPlow hPhigh hKP hKPperp))

end Real

end

end Section8
end DavisKahan1970
end TauCeti
