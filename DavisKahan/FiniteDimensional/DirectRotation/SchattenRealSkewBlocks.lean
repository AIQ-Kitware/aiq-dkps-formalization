/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealSkewSpectrum
public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealSourcePair
public import ForTauCeti.Analysis.InnerProductSpace.Projection.InvariantSubspace
public import ForTauCeti.Analysis.InnerProductSpace.Projection.TwoBlocks
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-! # Real stationary blocks on squared-gradient eigenspaces -/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open SchattenPhaseTransition
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The two-phase model on an invariant real block. The projection and
complex structure are presented as ambient maps preserving the block. -/
@[expose]
def HasRealTwoPhaseBlock (P W : E →L[ℝ] E) (N : Submodule ℝ E) : Prop :=
  ∃ (a b : ℝ), a ∈ Set.Ioo 0 Real.pi ∧ b ∈ Set.Ioo 0 Real.pi ∧
    ∃ J Q : E →L[ℝ] E, star J = -J ∧ P * J = J * (1 - P) ∧
      Commute W J ∧ Commute Q J ∧
      ∀ x ∈ N, J x ∈ N ∧ Q x ∈ N ∧ J (J x) = -x ∧ Q (Q x) = Q x ∧
        W x = Real.cos a • x + Real.sin a • J x +
          ((Real.cos b - Real.cos a) • Q x + (Real.sin b - Real.sin a) • J (Q x))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem preserves_eigenspace
    (D T : E →L[ℝ] E) (h : Commute D T) (r : ℝ) :
    ∀ x ∈ Module.End.eigenspace D.toLinearMap r, T x ∈ Module.End.eigenspace D.toLinearMap r := by
  intro x hx
  have he : D (T x) = T (D x) := congrArg (fun F : E →L[ℝ] E => F x) h.eq
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  change D (T x) = _
  change D x = _ at hx
  rw [he, hx, map_smul]

omit [FiniteDimensional ℝ E] in
private theorem star_restrict_eq_of_star_eq
    (N : Submodule ℝ E) [CompleteSpace N] (A B : E →L[ℝ] E) (h : star A = B)
    (hA : ∀ x ∈ N, A x ∈ N) (hB : ∀ x ∈ N, B x ∈ N) :
    star (A.restrict hA) = B.restrict hB := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  have hA' : ∀ x ∈ N, A.adjoint x ∈ N := by simpa only [← ContinuousLinearMap.star_eq_adjoint, h] using hB
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_restrict hA hA']
  change A.adjoint (x : E) = B x
  rw [← ContinuousLinearMap.star_eq_adjoint, h]

omit [CompleteSpace E] in
private theorem exists_orthogonal_refinement_of_real_eigenspaces
    (D : E →L[ℝ] E) (hD : D.toLinearMap.IsSymmetric) (good : Submodule ℝ E → Prop)
    (refineLevel : ∀ r : Module.End.Eigenvalues D.toLinearMap,
      let L := Module.End.eigenspace D.toLinearMap r.val
      ∃ F : Finset (Submodule ℝ L),
        (∀ N ∈ F, good (N.map L.subtype)) ∧
        (F : Set (Submodule ℝ L)).Pairwise Submodule.IsOrtho ∧ F.sup id = ⊤) :
    ∃ H : Finset (Submodule ℝ E), (∀ N ∈ H, good N) ∧
      (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho ∧ H.sup id = ⊤ := by
  classical
  let I := Module.End.Eigenvalues D.toLinearMap
  let L (r : I) := Module.End.eigenspace D.toLinearMap r.val
  choose F hF horth hspan using refineLevel
  let G (i : I) := (F i).image (fun N => N.map (L i).subtype)
  let H := Finset.univ.biUnion G
  have hcover (i : I) : (G i).sup id = L i := by
    apply le_antisymm
    · apply Finset.sup_le
      rintro N hN
      obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hN
      rintro x ⟨z, _, rfl⟩
      exact z.property
    · have hle : (F i).sup id ≤ ((G i).sup id).comap (L i).subtype := by
        apply Finset.sup_le
        intro N hN z hz
        have hmem : N.map (L i).subtype ∈ G i := Finset.mem_image_of_mem _ hN
        have hsup : N.map (L i).subtype ≤ (G i).sup id := Finset.le_sup (f := id) hmem
        exact hsup ⟨z, hz, rfl⟩
      rw [hspan i] at hle
      intro x hx
      exact hle (show (⟨x, hx⟩ : L i) ∈ ⊤ from Submodule.mem_top)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro N hN
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hN
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hi
    exact hF i M hM
  · intro N hN M hM hne
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hN
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hM
    by_cases hij : i = j
    · subst j
      obtain ⟨N₀, hN₀, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨M₀, hM₀, rfl⟩ := Finset.mem_image.mp hj
      exact (horth i hN₀ hM₀ (fun eq => hne (congrArg (fun S => S.map (L i).subtype) eq))).map
        (L i).subtypeₗᵢ
    · have hh : (L i).IsOrtho (L j) := by
        rw [Submodule.isOrtho_iff_inner_eq]
        intro x hx y hy
        exact hD.orthogonalFamily_eigenspaces (fun hv => hij (Subtype.ext hv)) ⟨x, hx⟩ ⟨y, hy⟩
      exact hh.mono ((Finset.le_sup (f := id) hi).trans (hcover i).le)
        ((Finset.le_sup (f := id) hj).trans (hcover j).le)
  · have htop : (⨆ i : I, L i) = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp hD.orthogonalComplement_iSup_eigenspaces_eq_bot'
    apply top_unique
    rw [← htop]
    apply iSup_le
    intro i
    rw [← hcover i]
    exact Finset.sup_le fun N hN =>
      Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hN⟩)

/-- The real squared-gradient eigenspaces refine into invariant blocks of
dimension at most four. The zero level uses the two-projection decomposition
of the source and the reflection; positive levels carry the normalized real
complex structure and their two rotation phases. -/
theorem exists_real_blocks_of_skew_gradient
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (P : E →L[ℝ] E) (hP : IsStarProjection P) (W : unitary (E →L[ℝ] E))
    (A : E →L[ℝ] E)
    (hA : TauCeti.RealComplexification.complexify A = Complex.I •
      schattenUnitaryGradient p (TauCeti.RealComplexification.complexify (W : E →L[ℝ] E)))
    (hAstar : star A = -A) (hAW : Commute A (W : E →L[ℝ] E))
    (hAP : A * P = (1 - P) * A) :
    ∃ H : Finset (Submodule ℝ E),
      (∀ N ∈ H, N ≠ ⊥ ∧ Module.finrank ℝ N ≤ 4 ∧
        (∀ x ∈ N, P x ∈ N) ∧ (∀ x ∈ N, (W : E →L[ℝ] E) x ∈ N) ∧
        (Module.finrank ℝ N ≤ 2 ∨ HasRealTwoPhaseBlock P (W : E →L[ℝ] E) N)) ∧
      (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho ∧ H.sup id = ⊤ := by
  let W₀ := (W : E →L[ℝ] E)
  let D := -(A * A)
  have hDstar : IsSelfAdjoint D := by
    change star D = D
    simp only [D, star_neg, star_mul, hAstar, neg_mul_neg]
  have hPA : P * A = A * (1 - P) := by
    rw [sub_mul, one_mul] at hAP
    rw [mul_sub, mul_one, hAP, sub_sub_cancel]
  have hPD : Commute D P := by
    change -(A * A) * P = P * -(A * A)
    rw [neg_mul, mul_neg, mul_assoc A A, hAP, ← mul_assoc, ← hPA, mul_assoc]
  have hDW : Commute D W₀ := (hAW.mul_left hAW).neg_left
  have hDA : Commute D A := ((Commute.refl A).mul_left (Commute.refl A)).neg_left
  apply exists_orthogonal_refinement_of_real_eigenspaces D hDstar.isSymmetric
  intro r
  let L := Module.End.eigenspace D.toLinearMap r.val
  have hL (x : L) : D x = r.val • (x : E) := Module.End.mem_eigenspace_iff.mp x.property
  have hPL : ∀ x ∈ L, P x ∈ L := preserves_eigenspace D P hPD _
  have hWL : ∀ x ∈ L, W₀ x ∈ L := preserves_eigenspace D W₀ hDW _
  have hAL : ∀ x ∈ L, A x ∈ L := preserves_eigenspace D A hDA _
  have hpos : 0 ≤ r.val := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot r.property
    have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left A x
    rw [← ContinuousLinearMap.star_eq_adjoint, hAstar] at h
    change ‖A x‖ ^ 2 = RCLike.re ⟪D x, x⟫_ℝ at h
    rw [hL ⟨x, hx⟩, real_inner_smul_left, RCLike.re_to_real, real_inner_self_eq_norm_sq] at h
    by_contra hn
    have hm := mul_neg_of_neg_of_pos (lt_of_not_ge hn) (sq_pos_of_pos (norm_pos_iff.mpr hx0))
    linarith [sq_nonneg (‖A x‖)]
  let PL := P.restrict hPL
  have hPLproj : IsStarProjection PL := by
    refine ⟨?_, ?_⟩
    · change PL * PL = PL
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      exact congrArg (fun F : E →L[ℝ] E => F x) hP.isIdempotentElem.eq
    · exact star_restrict_eq_of_star_eq L P P hP.isSelfAdjoint.star_eq hPL hPL
  have lift_inv (N : Submodule ℝ L) (B : E →L[ℝ] E) (hBL : ∀ x ∈ L, B x ∈ L)
      (hBN : ∀ x ∈ N, B.restrict hBL x ∈ N) :
      ∀ x ∈ N.map L.subtype, B x ∈ N.map L.subtype := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨B.restrict hBL z, hBN z hz, rfl⟩
  have rank_map (N : Submodule ℝ L) :
      Module.finrank ℝ (N.map L.subtype) = Module.finrank ℝ N :=
    Submodule.finrank_map_subtype_eq L N
  have nonzero_map (N : Submodule ℝ L) (hN : N ≠ ⊥) : N.map L.subtype ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    intro h
    have hmem : (x : E) ∈ N.map L.subtype := ⟨x, hx, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hx0 (Subtype.ext hmem)
  rcases eq_or_lt_of_le hpos with hzero | hgt
  · have hsymmetric (x : L) : W₀ x = star W₀ x := by
      apply real_unitary_eq_adjoint_on_zero_gradient_level p (by linarith) W A hA
      rw [hL x, ← hzero, zero_smul]
    let WL := W₀.restrict hWL
    have hWstarL : ∀ x ∈ L, star W₀ x ∈ L := by
      intro x hx
      rw [← hsymmetric ⟨x, hx⟩]
      exact hWL x hx
    have hWLstar : star WL = WL := by
      rw [show star WL = (star W₀).restrict hWstarL from
        star_restrict_eq_of_star_eq L W₀ (star W₀) rfl hWL hWstarL]
      ext x
      exact (hsymmetric x).symm
    have hWLsq : WL * WL = 1 := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      change W₀ (W₀ x) = (x : E)
      rw [hsymmetric x]
      exact congrArg (fun F : E →L[ℝ] E => F x) (Unitary.mul_star_self_of_mem W.property)
    let QL := (1 / 2 : ℝ) • (1 - WL)
    have hQL : IsStarProjection QL := by
      refine ⟨?_, ?_⟩
      · change QL * QL = QL
        apply ContinuousLinearMap.ext
        intro x
        have he : WL (WL x) = x := congrArg (fun B : L →L[ℝ] L => B x) hWLsq
        change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (x - WL x) -
          WL ((1 / 2 : ℝ) • (x - WL x))) = (1 / 2 : ℝ) • (x - WL x)
        rw [map_smul, map_sub, he]
        module
      · change star ((1 / 2 : ℝ) • (1 - WL)) = (1 / 2 : ℝ) • (1 - WL)
        rw [star_smul, star_trivial, star_sub (1 : L →L[ℝ] L) WL, star_one, hWLstar]
    obtain ⟨F, hF, horth, hspan⟩ := exists_orthogonal_blocks_of_two_projections PL QL hPLproj hQL
    refine ⟨F, ?_, horth, hspan⟩
    intro N hN
    obtain ⟨hN0, hdim, hPN, hQN⟩ := hF N hN
    have hWN : ∀ x ∈ N, WL x ∈ N := by
      intro x hx
      have he : WL x = x - (2 : ℝ) • QL x := by
        change WL x = x - (2 : ℝ) • ((1 / 2 : ℝ) • (x - WL x))
        module
      rw [he]
      exact N.sub_mem hx (N.smul_mem _ (hQN x hx))
    exact ⟨nonzero_map N hN0, (rank_map N ▸ hdim).trans (by decide),
      lift_inv N P hPL hPN, lift_inv N W₀ hWL hWN, Or.inl (rank_map N ▸ hdim)⟩
  · let g := Real.sqrt r.val
    have hg : 0 < g := Real.sqrt_pos.mpr hgt
    have hg2 : g ^ 2 = r.val := Real.sq_sqrt hpos
    obtain ⟨a, ha, b, hb, _, Q, hQstar, hQA, hmodel⟩ :=
      exists_real_two_phase_model_of_squared_gradient_level p g hp1 hp2 hg W A hA hAstar hAW
    let J := g⁻¹ • A
    have hJL : ∀ x ∈ L, J x ∈ L := fun x hx => L.smul_mem _ (hAL x hx)
    have hQL : ∀ x ∈ L, Q x ∈ L :=
      preserves_eigenspace D Q ((hQA.symm.mul_left hQA.symm).neg_left) _
    let JL := J.restrict hJL
    let QL := Q.restrict hQL
    have hJstar : star J = -J := by simp only [J, star_smul, star_trivial, hAstar, smul_neg]
    have hPJ : P * J = J * (1 - P) := by
      dsimp only [J]
      rw [mul_smul_comm, smul_mul_assoc, hPA]
    have hQJ : Commute Q J := hQA.smul_right _
    have hWJ : Commute W₀ J := hAW.symm.smul_right _
    have hJsq (x : L) : J (J (x : E)) = -(x : E) := by
      have hx : A (A (x : E)) = -(r.val • (x : E)) := by
        have hh := hL x
        change -A (A x) = _ at hh
        exact neg_eq_iff_eq_neg.mp hh
      change g⁻¹ • A (g⁻¹ • A x) = _
      have hcoef : g⁻¹ * (g⁻¹ * r.val) = 1 := by
        rw [← hg2, ← mul_assoc, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hg.ne')]
      rw [map_smul, hx, smul_neg, smul_neg, smul_smul, smul_smul, mul_assoc, hcoef, one_smul]
    have hQQ (x : L) : Q (Q (x : E)) = Q x := (hmodel x (hg2 ▸ hL x)).1
    have hWLmodel (x : L) := (hmodel x (hg2 ▸ hL x)).2
    have hJLstar : star JL = -JL := by
      have hinv : ∀ x ∈ L, -J x ∈ L := fun x hx => L.neg_mem (hJL x hx)
      rw [show star JL = (-J).restrict hinv from star_restrict_eq_of_star_eq L J (-J) hJstar hJL hinv]
      ext x
      rfl
    have hJLsq : JL * JL = -1 := by
      apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext (hJsq x)
    have hQLproj : IsStarProjection QL := by
      refine ⟨?_, star_restrict_eq_of_star_eq L Q Q hQstar.star_eq hQL hQL⟩
      change QL * QL = QL
      apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext (hQQ x)
    have hPLJ : PL * JL = JL * (1 - PL) := by
      apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext (congrArg (fun F : E →L[ℝ] E => F x) hPJ)
    have hQLJ : Commute QL JL := by
      change QL * JL = JL * QL
      apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext (congrArg (fun F : E →L[ℝ] E => F x) hQJ.eq)
    obtain ⟨F, hF, horth, hspan⟩ := exists_orthogonal_blocks_of_projections_and_complexStructure
      PL QL JL hPLproj hQLproj hJLstar hJLsq hPLJ hQLJ
    refine ⟨F, ?_, horth, hspan⟩
    intro N hN
    obtain ⟨hN0, hNdim, hPN, hQN, hJN⟩ := hF N hN
    have hJm := lift_inv N J hJL hJN
    have hQm := lift_inv N Q hQL hQN
    have hWm : ∀ x ∈ N.map L.subtype, W₀ x ∈ N.map L.subtype := by
      rintro _ ⟨x, hx, rfl⟩
      let M := N.map L.subtype
      have hmem : (x : E) ∈ M := ⟨x, hx, rfl⟩
      change W₀ (x : E) ∈ M
      rw [hWLmodel x]
      exact M.add_mem
        (M.add_mem (M.smul_mem _ hmem) (M.smul_mem _ (hJm _ hmem)))
        (M.add_mem (M.smul_mem _ (hQm _ hmem)) (M.smul_mem _ (hJm _ (hQm _ hmem))))
    refine ⟨nonzero_map N hN0, rank_map N ▸ hNdim, lift_inv N P hPL hPN, hWm,
      Or.inr ⟨a, b, ha, hb, J, Q, hJstar, hPJ, hWJ, hQJ, ?_⟩⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hm : (z : E) ∈ N.map L.subtype := ⟨z, hz, rfl⟩
    exact ⟨hJm _ hm, hQm _ hm, hJsq z, hQQ z, hWLmodel z⟩

/-- A positive-gradient block is balanced, and in dimension four its
displacement dominates the paired cost on the two-phase boundary. -/
theorem HasRealTwoPhaseBlock.finrank_and_edge_bound
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (K : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E) (N : Submodule ℝ E)
    (V : N ≃ₗᵢ[ℝ] N) (hV : ∀ x : N, (V x : E) = T x)
    (hPN : ∀ x ∈ N, K.starProjection x ∈ N)
    (hblock : HasRealTwoPhaseBlock K.starProjection (T : E →L[ℝ] E) N) :
    let F := K.comap N.subtype
    let B := F.map V.toLinearMap
    let h := (F.principalAngles B 0 + F.principalAngles B 1) / 2
    let d := (F.principalAngles B 0 - F.principalAngles B 1) / 2
    Module.finrank ℝ N = 2 * Module.finrank ℝ F ∧
      (Module.finrank ℝ N = 4 →
        2 * phasePower p.toReal h (max d (optimalPhase p.toReal h)) ≤
          UnitarilyInvariantSeminorm.schatten ℝ N N p
            (LinearMap.id - V.toLinearMap) ^ p.toReal) := by
  obtain ⟨a, b, ha, hb, J, Q, hJstar, hPJ, hWJ, hQJ, hmodel⟩ := hblock
  let F := K.comap N.subtype
  have hJN (x : E) (hx : x ∈ N) := (hmodel x hx).1
  have hQN (x : E) (hx : x ∈ N) := (hmodel x hx).2.1
  let JN := J.restrict hJN
  let QN := Q.restrict hQN
  have hJNstar : star JN = -JN := by
    have hinv : ∀ x ∈ N, -J x ∈ N := fun x hx => N.neg_mem (hJN x hx)
    exact star_restrict_eq_of_star_eq N J (-J) hJstar hJN hinv
  have hJN₂ : JN * JN = -1 := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (hmodel x x.property).2.2.1
  have hPJN : F.starProjection * JN = JN * (1 - F.starProjection) := by
    have he : F.starProjection = K.starProjection.restrict hPN := by
      apply ContinuousLinearMap.ext
      intro x
      exact Subtype.ext (K.starProjection_comap_subtype_apply_of_invariant N hPN x)
    rw [he]
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun A : E →L[ℝ] E => A x) hPJ)
  refine ⟨finrank_eq_two_mul_of_complexStructure F JN hJNstar hJN₂ hPJN, fun hdim => ?_⟩
  have hVJN : Commute (V : N →L[ℝ] N) JN := by
    change (V : N →L[ℝ] N) * JN = JN * (V : N →L[ℝ] N)
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (V (JN x) : E) = J (V x : E)
    rw [hV, hV]
    exact congrArg (fun A : E →L[ℝ] E => A x) hWJ.eq
  have hQJN : Commute QN JN := by
    change QN * JN = JN * QN
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun A : E →L[ℝ] E => A x) hQJ.eq)
  have hQN₂ : QN * QN = QN := by
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (hmodel x x.property).2.2.2.1
  have hVN (x : N) : V x = Real.cos a • x + Real.sin a • JN x +
      ((Real.cos b - Real.cos a) • QN x + (Real.sin b - Real.sin a) • JN (QN x)) := by
    apply Subtype.ext
    rw [hV]
    exact (hmodel x x.property).2.2.2.2
  exact (det_and_schatten_edge_bound_of_real_two_phase_model p hp hp1 hp2 F V hdim
    JN QN hJNstar hJN₂ hPJN hVJN hQJN hQN₂ a b ha hb hVN).2

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
