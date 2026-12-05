/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealRestrictions
public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealStationaryPair
public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealSkewBlocks

/-!
# Exact angle costs on the actual blocks of every real global minimum

The complete orthogonal family supplied by real spectral-gradient descent
has actual restricted source ranks at most two. Its accepted angle
multisets partition the original pair's angles, including all zero slots.
Every block cost is explicit: the clipped two-angle formula in dimension
four, the one-angle minimum on balanced planes, and zero on fixed blocks.

This supplies an exact angle-cost certificate for every ambient real
global minimum. A minimum over arbitrary combinatorial matchings still
requires constructing a transporter for each allowed matching and removing
the zero slots without changing the matching value.
-/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open SchattenPhaseTransition
open TauCeti.RealComplexification TauCeti.DavisKahan.Foundation.RealComplexification
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The unrestricted one-angle real Schatten power minimum. -/
@[expose]
def realSingleSchattenCost (p theta : ℝ) : ℝ :=
  min (2 * phaseChord theta^p) ((2 : ℝ)^p)

/-- Positive-determinant two-angle cost, on decreasing principal angles. -/
@[expose]
def realPositivePairSchattenCost (p theta psi : ℝ) : ℝ :=
  let h := (theta + psi)/2
  let d := (theta - psi)/2
  2 * phasePower p h (max d (optimalPhase p h))

/-- The unrestricted ordered two-angle real Schatten power minimum.
Its use below is on the accepted decreasing principal angles. -/
@[expose]
def realPairSchattenCost (p theta psi : ℝ) : ℝ :=
  let h := (theta + psi)/2
  let d := (theta - psi)/2
  min (2 * phasePower p h (max d (optimalPhase p h)))
    ((2 : ℝ)^p + 2 * phaseChord psi^p)

/-- A fixed source direction has zero one-angle cost. -/
@[simp] theorem realSingleSchattenCost_zero (p : ℝ) (hp : 0 < p) :
    realSingleSchattenCost p 0 = 0 := by
  simp [realSingleSchattenCost, phaseChord, Real.zero_rpow hp.ne', Real.rpow_nonneg]

/-- When one angle vanishes, the paired phase interval is the single point
at half the other angle. -/
theorem phasePower_pair_zero (p theta : ℝ) (hp : 1 ≤ p) (htheta : 0 ≤ theta) :
    phasePower p (theta / 2) (max (theta / 2) (optimalPhase p (theta / 2))) =
      phaseChord theta ^ p := by
  have hphase := (optimalPhase_spec p (theta/2) hp (by linarith)).1.2
  have hsum : theta/2 + theta/2 = theta := by ring
  simp [max_eq_left hphase, phasePower, hsum, phaseChord,
    Real.zero_rpow (show p ≠ 0 by linarith)]

/-- Pairing a nonnegative angle with a zero angle gives its one-angle cost
when both determinant classes are allowed. -/
theorem realPairSchattenCost_zero (p theta : ℝ) (hp : 1 ≤ p) (htheta : 0 ≤ theta) :
    realPairSchattenCost p theta 0 = realSingleSchattenCost p theta := by
  simp [realPairSchattenCost, realSingleSchattenCost, phasePower_pair_zero p theta hp htheta,
    phaseChord, Real.zero_rpow (show p ≠ 0 by linarith)]

/-- The contribution of a reducing block, with a given cost for its ordered pair
of angles in dimension four. Smaller blocks contribute singleton costs. -/
@[expose]
def realSchattenAngleBlockCostWith (p : ℝ) (pair : ℝ → ℝ → ℝ)
    (K L : Submodule ℝ E) : ℝ :=
  if Module.finrank ℝ E = 4 then
    pair (K.principalAngles L 0) (K.principalAngles L 1)
  else ∑ j : Fin (Module.finrank ℝ K), realSingleSchattenCost p (K.principalAngles L j)

/-- Exact cost assigned to an actual small block. Fixed blocks of dimension
at most two contribute the sum of their zero-angle one-angle costs. -/
@[expose]
def realSchattenAngleBlockCost (p : ℝ) (K L : Submodule ℝ E) : ℝ :=
  realSchattenAngleBlockCostWith p (realPairSchattenCost p) K L

/-- Every real global minimum has a complete actual reducing family with
at most two source-angle entries per member. Its explicit angle costs sum
to the ambient minimum, and its complete accepted angle multiset is exactly
the original pair's multiset. This holds in every finite ambient dimension
and source rank, with no endpoint, multiplicity or determinant exclusions. -/
theorem exists_real_schatten_angle_cost_decomposition [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (K : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E)
    (hmin : IsMinOn
      (fun W : E →L[ℝ] E => UnitarilyInvariantSeminorm.schatten ℝ E E p
        (LinearMap.id - W.toLinearMap) ^ p.toReal)
      {W | W ∈ unitary (E →L[ℝ] E) ∧ W * K.starProjection * star W =
        (T : E →L[ℝ] E) * K.starProjection * star (T : E →L[ℝ] E)} (T : E →L[ℝ] E)) :
    ∃ H : Finset (Submodule ℝ E),
      (∀ N ∈ H, N ≠ ⊥ ∧ Module.finrank ℝ N ≤ 4 ∧
        Module.finrank ℝ (K.comap N.subtype) ≤ 2 ∧
        (Module.finrank ℝ N = 4 → Module.finrank ℝ (K.comap N.subtype) = 2) ∧
        (∀ x ∈ N, K.starProjection x ∈ N) ∧
        (∀ x ∈ N, (K.map T.toLinearMap).starProjection x ∈ N) ∧
        (∀ x ∈ N, T x ∈ N)) ∧
      (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho ∧ H.sup id = ⊤ ∧
      K.principalAngleMultiset (K.map T.toLinearMap) =
        ∑ N : {N : Submodule ℝ E // N ∈ H},
          (K.comap N.val.subtype).principalAngleMultiset
            ((K.map T.toLinearMap).comap N.val.subtype) ∧
      UnitarilyInvariantSeminorm.schatten ℝ E E p
        (LinearMap.id - T.toLinearMap) ^ p.toReal =
        ∑ N : {N : Submodule ℝ E // N ∈ H},
          realSchattenAngleBlockCost p.toReal (K.comap N.val.subtype)
            ((K.map T.toLinearMap).comap N.val.subtype) := by
  classical
  obtain ⟨H, hH, horth, hspan, hsum, hangles⟩ :=
    exists_complete_globally_minimizing_blocks_real p hp hp1 hp2 K T hmin
  refine ⟨H, ?_, horth, hspan, hangles, ?_⟩
  · intro N hN
    obtain ⟨hN0, hNdim, hPN, V, hV, _, hclass, _, _⟩ := hH N hN
    refine ⟨hN0, hNdim, ?_, ?_, hPN,
      K.starProjection_map_mem_of_isometry_restriction N T V hV hPN, ?_⟩
    · rcases hclass with hfixed | htwo | hfour
      · exact (K.comap N.subtype).finrank_le.trans hfixed.1
      · omega
      · omega
    · intro hfour
      rcases hclass with hfixed | htwo | hfourRank
      · omega
      · omega
      · exact hfourRank.2
    · intro x hx
      rw [← hV ⟨x, hx⟩]
      exact (V ⟨x, hx⟩).property
  · rw [hsum]
    apply Finset.sum_congr rfl
    intro N _
    obtain ⟨_, _, _, V, hV, _, hclass, hfour, htwo⟩ := hH N.val N.property
    have htarget := K.map_comap_subtype_of_isometry_restriction
      (K.map T.toLinearMap) N.val T V rfl hV
    have hcompression :
        N.val.orthogonalProjectionOnto.toLinearMap ∘ₗ T.toLinearMap ∘ₗ N.val.subtype =
          V.toLinearMap := by
      apply LinearMap.ext
      intro x
      change N.val.orthogonalProjectionOnto (T x) = V x
      rw [← hV]
      exact N.val.orthogonalProjectionOnto_mem_subspace_eq_self (V x)
    rw [hcompression]
    unfold realSchattenAngleBlockCost realSchattenAngleBlockCostWith
    by_cases hNfour : Module.finrank ℝ N.val = 4
    · rw [ite_eq_left hNfour, ← htarget]
      exact hfour hNfour
    · rw [ite_eq_right hNfour]
      rcases hclass with hfixed | htwoRank | hfourRank
      · have hVL : V.toLinearMap = LinearMap.id :=
          congrArg ContinuousLinearMap.toLinearMap hfixed.2
        have htargetSelf : (K.map T.toLinearMap).comap N.val.subtype =
            K.comap N.val.subtype := by
          rw [← htarget, hVL, Submodule.map_id]
        simp [hVL, htargetSelf, realSingleSchattenCost, Submodule.principalAngles_self,
          phaseChord, Real.zero_rpow (show p.toReal ≠ 0 by linarith), Real.rpow_nonneg]
      · rw [htwoRank.2, Fin.sum_univ_one, ← htarget]
        exact htwo htwoRank.1 htwoRank.2
      · exact (hNfour hfourRank.1).elim

private theorem angle_cost_lower_decomposition_of_blocks [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (pair : ℝ → ℝ → ℝ)
    (K : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E)
    (H : Finset (Submodule ℝ E))
    (hH : ∀ N ∈ H, N ≠ ⊥ ∧ Module.finrank ℝ N ≤ 4)
    (hKI : ∀ i : {N : Submodule ℝ E // N ∈ H}, ∀ x ∈ i.val, K.starProjection x ∈ i.val)
    (hTI : ∀ i : {N : Submodule ℝ E // N ∈ H}, ∀ x ∈ i.val, T x ∈ i.val)
    (horth : (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho) (hspan : H.sup id = ⊤)
    (hlarge : ∀ (N : Submodule ℝ E), N ∈ H → 2 < Module.finrank ℝ N →
      ∀ (V : N ≃ₗᵢ[ℝ] N), (∀ x : N, (V x : E) = T x) →
      Module.finrank ℝ N = 4 ∧ Module.finrank ℝ (K.comap N.subtype) = 2 ∧
        pair
          ((K.comap N.subtype).principalAngles ((K.comap N.subtype).map V.toLinearMap) 0)
          ((K.comap N.subtype).principalAngles ((K.comap N.subtype).map V.toLinearMap) 1) ≤
            UnitarilyInvariantSeminorm.schatten ℝ N N p
              (LinearMap.id - V.toLinearMap) ^ p.toReal) :
      (∀ N ∈ H, N ≠ ⊥ ∧ Module.finrank ℝ N ≤ 4 ∧
        Module.finrank ℝ (K.comap N.subtype) ≤ 2 ∧
        (Module.finrank ℝ N = 4 → Module.finrank ℝ (K.comap N.subtype) = 2) ∧
        (∀ x ∈ N, K.starProjection x ∈ N) ∧
        (∀ x ∈ N, (K.map T.toLinearMap).starProjection x ∈ N) ∧
        (∀ x ∈ N, T x ∈ N)) ∧
      (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho ∧ H.sup id = ⊤ ∧
      (∑ N : {N : Submodule ℝ E // N ∈ H},
          realSchattenAngleBlockCostWith p.toReal pair (K.comap N.val.subtype)
            ((K.map T.toLinearMap).comap N.val.subtype)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ E E p
          (LinearMap.id - T.toLinearMap) ^ p.toReal := by
  classical
  let I := {N : Submodule ℝ E // N ∈ H}
  let W (i : I) := i.val
  let A (i : I) := K.comap (W i).subtype
  let B (i : I) := (K.map T.toLinearMap).comap (W i).subtype
  let Vlin (i : I) : W i →ₗᵢ[ℝ] W i :=
    { toLinearMap := T.toLinearMap.restrict (hTI i)
      norm_map' := fun x => T.norm_map x }
  let V (i : I) := LinearIsometryEquiv.ofSurjective (Vlin i)
    (LinearMap.injective_iff_surjective.mp (Vlin i).injective)
  have hV (i : I) (x : W i) : (V i x : E) = T x := rfl
  have hLI (i : I) : ∀ x ∈ W i, (K.map T.toLinearMap).starProjection x ∈ W i :=
    K.starProjection_map_mem_of_isometry_restriction (W i) T (V i) (hV i) (hKI i)
  have htarget (i : I) : B i = (A i).map (V i).toLinearMap :=
    (K.map_comap_subtype_of_isometry_restriction (K.map T.toLinearMap) (W i) T (V i) rfl (hV i)).symm
  have horthI : OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ) := by
    intro i j hij x y
    exact (horth i.property j.property (fun heq => hij (Subtype.ext heq))).inner_eq
      x.property y.property
  have hspanI : (⨆ i : I, W i) = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact Finset.sup_le (fun N hN => le_iSup W ⟨N, hN⟩)
  have hclass (i : I) : Module.finrank ℝ (W i) ≤ 2 ∨
      (Module.finrank ℝ (W i) = 4 ∧ Module.finrank ℝ (A i) = 2 ∧
        pair
          ((A i).principalAngles ((A i).map (V i).toLinearMap) 0)
          ((A i).principalAngles ((A i).map (V i).toLinearMap) 1) ≤
          UnitarilyInvariantSeminorm.schatten ℝ (W i) (W i) p
            (LinearMap.id - (V i).toLinearMap) ^ p.toReal) := by
    by_cases h : Module.finrank ℝ (W i) ≤ 2
    · exact Or.inl h
    · exact Or.inr (hlarge (W i) i.property (lt_of_not_ge h) (V i) (hV i))
  refine ⟨?_, horth, hspan, ?_⟩
  · intro N hN
    let i : I := ⟨N, hN⟩
    have hd := (A i).finrank_le
    have hsmall : Module.finrank ℝ (A i) ≤ 2 := by
      rcases hclass i with h2 | ⟨h4, hF, _⟩ <;> omega
    have hbalanced (h4 : Module.finrank ℝ (W i) = 4) : Module.finrank ℝ (A i) = 2 := by
      rcases hclass i with h2 | ⟨h4, hF, _⟩ <;> omega
    exact ⟨(hH N hN).1, (hH N hN).2, hsmall, hbalanced, hKI i, hLI i, hTI i⟩
  · change (∑ i : I, realSchattenAngleBlockCostWith p.toReal pair (A i) (B i)) ≤
      UnitarilyInvariantSeminorm.schatten ℝ E E p
        (LinearMap.id - (T : E →L[ℝ] E).toLinearMap) ^ p.toReal
    rw [schatten_displacement_rpow_of_orthogonal_blocks W horthI hspanI (T : E →L[ℝ] E) hTI p hp]
    apply Finset.sum_le_sum
    intro i _
    have hcompression :
        (W i).orthogonalProjectionOnto.toLinearMap ∘ₗ
          (T : E →L[ℝ] E).toLinearMap ∘ₗ (W i).subtype = (V i).toLinearMap := by
      apply LinearMap.ext
      intro x
      change (W i).orthogonalProjectionOnto (T x) = V i x
      rw [← hV i]
      exact (W i).orthogonalProjectionOnto_mem_subspace_eq_self (V i x)
    rw [hcompression, realSchattenAngleBlockCostWith]
    by_cases hfour : Module.finrank ℝ (W i) = 4
    · rw [ite_eq_left hfour, htarget i]
      rcases hclass i with htwo | ⟨_, _, hbound⟩
      · omega
      · exact hbound
    · rw [ite_eq_right hfour]
      have hdim : Module.finrank ℝ (W i) ≤ 2 := by
        rcases hclass i with h2 | ⟨h4, hF, _⟩ <;> omega
      by_cases h1 : Module.finrank ℝ (A i) = 1
      · by_cases h2 : Module.finrank ℝ (W i) = 2
        · rw [h1, Fin.sum_univ_one, htarget i]
          exact real_two_schatten_cost_lower_bound p hp (A i) (V i) h2 h1
        · have htop : A i = ⊤ := Submodule.eq_top_of_finrank_eq (by have := (A i).finrank_le; omega)
          have hself : B i = A i := by
            rw [htarget, htop, Submodule.map_top, LinearMap.range_eq_top.mpr (V i).surjective]
          simp [hself, Submodule.principalAngles_self,
            realSingleSchattenCost_zero _ (show 0 < p.toReal by linarith), Real.rpow_nonneg]
      · have hA := (A i).finrank_le
        rcases (by omega : Module.finrank ℝ (A i) = 0 ∨
            Module.finrank ℝ (A i) = Module.finrank ℝ (W i)) with he | he
        · simp [he, Real.rpow_nonneg]
        · have htop : A i = ⊤ := Submodule.eq_top_of_finrank_eq he
          have hself : B i = A i := by
            rw [htarget, htop, Submodule.map_top, LinearMap.range_eq_top.mpr (V i).surjective]
          simp [hself, Submodule.principalAngles_self,
            realSingleSchattenCost_zero _ (show 0 < p.toReal by linarith), Real.rpow_nonneg]

private theorem principalAngleMultiset_of_finset_blocks (K L : Submodule ℝ E)
    (H : Finset (Submodule ℝ E))
    (horth : (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho) (hspan : H.sup id = ⊤)
    (hKI : ∀ i : {N : Submodule ℝ E // N ∈ H}, ∀ x ∈ i.val, K.starProjection x ∈ i.val)
    (hLI : ∀ i : {N : Submodule ℝ E // N ∈ H}, ∀ x ∈ i.val, L.starProjection x ∈ i.val) :
    K.principalAngleMultiset L = ∑ N : {N : Submodule ℝ E // N ∈ H},
      (K.comap N.val.subtype).principalAngleMultiset (L.comap N.val.subtype) := by
  exact K.principalAngleMultiset_of_orthogonal_blocks L Subtype.val
    (fun i j hij x y =>
      (horth i.property j.property (fun h => hij (Subtype.ext h))).inner_eq x.property y.property)
    (top_unique (by rw [← hspan]; exact Finset.sup_le fun N hN => le_iSup Subtype.val ⟨N, hN⟩))
    hKI hLI

/-- For a global minimizer the block costs can be bounded directly, using
the stationary complex structure in dimension four and the one-angle
lower bound in dimension two. -/
theorem exists_real_schatten_angle_cost_lower_decomposition [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (K : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E)
    (hmin : IsMinOn
      (fun W : E →L[ℝ] E => UnitarilyInvariantSeminorm.schatten ℝ E E p
        (LinearMap.id - W.toLinearMap) ^ p.toReal)
      {W | W ∈ unitary (E →L[ℝ] E) ∧ W * K.starProjection * star W =
        (T : E →L[ℝ] E) * K.starProjection * star (T : E →L[ℝ] E)} (T : E →L[ℝ] E)) :
    ∃ H : Finset (Submodule ℝ E),
      (∀ N ∈ H, N ≠ ⊥ ∧ Module.finrank ℝ N ≤ 4 ∧
        Module.finrank ℝ (K.comap N.subtype) ≤ 2 ∧
        (Module.finrank ℝ N = 4 → Module.finrank ℝ (K.comap N.subtype) = 2) ∧
        (∀ x ∈ N, K.starProjection x ∈ N) ∧
        (∀ x ∈ N, (K.map T.toLinearMap).starProjection x ∈ N) ∧
        (∀ x ∈ N, T x ∈ N)) ∧
      (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho ∧ H.sup id = ⊤ ∧
      K.principalAngleMultiset (K.map T.toLinearMap) =
        ∑ N : {N : Submodule ℝ E // N ∈ H},
          (K.comap N.val.subtype).principalAngleMultiset
            ((K.map T.toLinearMap).comap N.val.subtype) ∧
      (∑ N : {N : Submodule ℝ E // N ∈ H},
          realSchattenAngleBlockCost p.toReal (K.comap N.val.subtype)
            ((K.map T.toLinearMap).comap N.val.subtype)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ E E p
          (LinearMap.id - T.toLinearMap) ^ p.toReal := by
  classical
  let U := Unitary.linearIsometryEquiv.symm T
  let Kc := complexifySubmodule K
  let Uc : unitary (RealComplexification E →L[ℂ] RealComplexification E) :=
    ⟨complexify (T : E →L[ℝ] E),
      (mem_unitary_complexify_iff _).mpr (by
        simpa only [U, Unitary.coe_symm_linearIsometryEquiv_apply] using U.property)⟩
  have hP := starProjection_complexifySubmodule K
  have hKc : conjugateOperator Kc.starProjection = Kc.starProjection := by
    change conjugateOperator (complexifySubmodule K).starProjection = _
    rw [hP, conjugateOperator_complexify]
  have hUc : conjugateOperator (Uc : RealComplexification E →L[ℂ] RealComplexification E) = Uc :=
    conjugateOperator_complexify _
  have hminc := isMinOn_complexify_transport_of_real p hp K.starProjection (T : E →L[ℝ] E) hmin
  obtain ⟨H, hH, horth, hspan⟩ :=
    exists_complete_real_blocks_with_halves_of_isLocalMinOn_real_transports p hp hp1 hp2 Kc hKc
      ((Uc : RealComplexification E →L[ℂ] RealComplexification E) * Kc.starProjection *
        star (Uc : RealComplexification E →L[ℂ] RealComplexification E))
      Uc hUc rfl (by exact (by simpa only [Kc, hP, Uc] using hminc :
        IsMinOn _ _ _).isLocalMinOn)
  let I := {N : Submodule ℝ E // N ∈ H}
  let W (i : I) := i.val
  let A (i : I) := K.comap (W i).subtype
  have hsource : realSubmodule Kc = K := realSubmodule_complexifySubmodule K
  have hPreal := realify_starProjection_realSubmodule Kc hKc
  rw [hsource] at hPreal
  have hTreal : realify (Uc : RealComplexification E →L[ℂ] RealComplexification E) =
      (T : E →L[ℝ] E) := by
    ext x
    simp only [Uc, realify_apply, re_complexify, re_ofReal]
  have hKI (i : I) : ∀ x ∈ W i, K.starProjection x ∈ W i := by
    simpa only [hPreal] using (hH i.val i.property).2.2.1
  have hTI (i : I) : ∀ x ∈ W i, T x ∈ W i := by
    intro x hx
    change (T : E →L[ℝ] E) x ∈ W i
    rw [← hTreal]
    exact (hH i.val i.property).2.2.2.1 x hx
  have hrank (i : I) : Module.finrank ℝ (A i) = Module.finrank ℝ ↥(W i ⊓ realSubmodule Kc) := by
    rw [hsource, ← Submodule.finrank_map_subtype_eq (W i) (A i)]
    exact congrArg (fun S : Submodule ℝ E => Module.finrank ℝ S) (Submodule.map_comap_subtype (W i) K)
  have hclass (i : I) : (Module.finrank ℝ (W i) = 2 ∧ Module.finrank ℝ (A i) = 1) ∨
      (Module.finrank ℝ (W i) = 4 ∧ Module.finrank ℝ (A i) = 2) ∨
      Module.finrank ℝ (W i) ≤ 2 := by
    rw [hrank]
    rcases (hH i.val i.property).2.2.2.2.1 with (h2 | h4) | hkernel
    · exact Or.inl h2
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr hkernel.1)
  have hlarge (N : Submodule ℝ E) (hN : N ∈ H) (hlarge : 2 < Module.finrank ℝ N)
      (V : N ≃ₗᵢ[ℝ] N) (hV : ∀ x : N, (V x : E) = T x) :
      Module.finrank ℝ N = 4 ∧ Module.finrank ℝ (K.comap N.subtype) = 2 ∧
        realPairSchattenCost p.toReal
          ((K.comap N.subtype).principalAngles ((K.comap N.subtype).map V.toLinearMap) 0)
          ((K.comap N.subtype).principalAngles ((K.comap N.subtype).map V.toLinearMap) 1) ≤
            UnitarilyInvariantSeminorm.schatten ℝ N N p
              (LinearMap.id - V.toLinearMap) ^ p.toReal := by
    let i : I := ⟨N, hN⟩
    have h4 : Module.finrank ℝ N = 4 ∧ Module.finrank ℝ (A i) = 2 := by
      change 2 < Module.finrank ℝ (W i) at hlarge
      rcases hclass i with h2 | h4 | hsmall
      · exact (by omega : False).elim
      · exact h4
      · exact (by omega : False).elim
    refine ⟨h4.1, h4.2, ?_⟩
    obtain ⟨g, S, hg, hSg, hSS, hSJ, hSU, hNS⟩ := (hH i.val i.property).2.2.2.2.2 h4.1
    have hRC : ∀ z, Kc.reflection (conjugation z) = conjugation (Kc.reflection z) := by
      have hR : conjugateOperator (Kc.reflection : RealComplexification E →L[ℂ] RealComplexification E) =
          Kc.reflection := by
        have hr : (Kc.reflection : RealComplexification E →L[ℂ] RealComplexification E) =
            (2 : ℂ) • Kc.starProjection - 1 := by
          simpa only [ofNat_smul_eq_nsmul] using Submodule.coe_reflection Kc
        rw [hr, conjugateOperator_sub, conjugateOperator_complex_smul, conjugateOperator_one, hKc]
        change star (2 : ℂ) • Kc.starProjection - 1 = (2 : ℂ) • Kc.starProjection - 1
        rw [star_ofNat]
      intro z
      have h := congrArg (fun F : RealComplexification E →L[ℂ] RealComplexification E =>
        F (conjugation z)) hR
      simpa only [conjugateOperator_apply, conjugation_involutive,
        LinearIsometryEquiv.coe_coe''] using h.symm
    have hbound := stationary_pair_det_and_schatten_edge_bound p hp hp1 hp2 Kc hRC Uc hUc
      (W i) V (by rw [hTreal]; intro x; change _ = T x; exact hV x) h4.1 g hg S hSg hSS hSJ hSU hNS
    simp only [hsource] at hbound
    exact (min_le_left _ _).trans hbound.2
  obtain ⟨hblocks, _, _, hcost⟩ :=
    angle_cost_lower_decomposition_of_blocks p hp hp1 (realPairSchattenCost p.toReal) K T H
      (fun N hN => ⟨(hH N hN).1, (hH N hN).2.1⟩) hKI hTI horth hspan hlarge
  exact ⟨H, hblocks, horth, hspan, principalAngleMultiset_of_finset_blocks K _ H horth hspan
    hKI (fun i => (hblocks i.val i.property).2.2.2.2.2.1), hcost⟩

/-- A real global minimizer supplies its matching cost bound through the
real squared-gradient blocks. -/
theorem exists_real_schatten_angle_cost_lower_decomposition_with_of_skew_gradient [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (pair : ℝ → ℝ → ℝ)
    (hpair : ∀ theta psi, pair theta psi ≤ realPositivePairSchattenCost p.toReal theta psi)
    (K : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E)
    (hmin : IsMinOn
      (fun W : E →L[ℝ] E => UnitarilyInvariantSeminorm.schatten ℝ E E p
        (LinearMap.id - W.toLinearMap) ^ p.toReal)
      {W | W ∈ unitary (E →L[ℝ] E) ∧ W * K.starProjection * star W =
        (T : E →L[ℝ] E) * K.starProjection * star (T : E →L[ℝ] E)} (T : E →L[ℝ] E)) :
    ∃ H : Finset (Submodule ℝ E),
      (∀ N ∈ H, N ≠ ⊥ ∧ Module.finrank ℝ N ≤ 4 ∧
        Module.finrank ℝ (K.comap N.subtype) ≤ 2 ∧
        (Module.finrank ℝ N = 4 → Module.finrank ℝ (K.comap N.subtype) = 2) ∧
        (∀ x ∈ N, K.starProjection x ∈ N) ∧
        (∀ x ∈ N, (K.map T.toLinearMap).starProjection x ∈ N) ∧
        (∀ x ∈ N, T x ∈ N)) ∧
      (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho ∧ H.sup id = ⊤ ∧
      (∑ N : {N : Submodule ℝ E // N ∈ H},
          realSchattenAngleBlockCostWith p.toReal pair (K.comap N.val.subtype)
            ((K.map T.toLinearMap).comap N.val.subtype)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ E E p
          (LinearMap.id - T.toLinearMap) ^ p.toReal := by
  let U := Unitary.linearIsometryEquiv.symm T
  have hU : (U : E →L[ℝ] E) = (T : E →L[ℝ] E) := Unitary.coe_symm_linearIsometryEquiv_apply T
  have hP : IsStarProjection K.starProjection :=
    ⟨K.isIdempotentElem_starProjection, isSelfAdjoint_starProjection K⟩
  obtain ⟨A, hA, hstar, hcomm, hexchange⟩ := exists_real_skew_schatten_gradient_of_isMinOn
    p hp hp1 K.starProjection hP U (by simpa only [hU] using hmin)
  obtain ⟨H, hH, horth, hspan⟩ := exists_real_blocks_of_skew_gradient p.toReal hp1 hp2
    K.starProjection hP U A hA hstar hcomm hexchange
  refine ⟨H, angle_cost_lower_decomposition_of_blocks p hp hp1 pair K T H
    (fun N hN => ⟨(hH N hN).1, (hH N hN).2.1⟩)
    (fun i => (hH i.val i.property).2.2.1)
    (fun i x hx => by
      change (T : E →L[ℝ] E) x ∈ i.val
      rw [← hU]
      exact (hH i.val i.property).2.2.2.1 x hx)
    horth hspan ?_⟩
  intro N hN hlarge V hV
  obtain ⟨_, hdim, hPN, _, hmodel⟩ := hH N hN
  rcases hmodel with hsmall | hmodel
  · omega
  · rw [hU] at hmodel
    have ⟨hrank, hbound⟩ := hmodel.finrank_and_edge_bound p hp hp1 hp2 K T N V hV hPN
    have hfour : Module.finrank ℝ N = 4 := by omega
    exact ⟨hfour, by omega, (hpair _ _).trans (hbound hfour)⟩

/-- A real global minimizer supplies its matching cost bound through the
real squared-gradient blocks. -/
theorem exists_real_schatten_angle_cost_lower_decomposition_of_skew_gradient [CompleteSpace E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (K : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E)
    (hmin : IsMinOn
      (fun W : E →L[ℝ] E => UnitarilyInvariantSeminorm.schatten ℝ E E p
        (LinearMap.id - W.toLinearMap) ^ p.toReal)
      {W | W ∈ unitary (E →L[ℝ] E) ∧ W * K.starProjection * star W =
        (T : E →L[ℝ] E) * K.starProjection * star (T : E →L[ℝ] E)} (T : E →L[ℝ] E)) :
    ∃ H : Finset (Submodule ℝ E),
      (∀ N ∈ H, N ≠ ⊥ ∧ Module.finrank ℝ N ≤ 4 ∧
        Module.finrank ℝ (K.comap N.subtype) ≤ 2 ∧
        (Module.finrank ℝ N = 4 → Module.finrank ℝ (K.comap N.subtype) = 2) ∧
        (∀ x ∈ N, K.starProjection x ∈ N) ∧
        (∀ x ∈ N, (K.map T.toLinearMap).starProjection x ∈ N) ∧
        (∀ x ∈ N, T x ∈ N)) ∧
      (H : Set (Submodule ℝ E)).Pairwise Submodule.IsOrtho ∧ H.sup id = ⊤ ∧
      K.principalAngleMultiset (K.map T.toLinearMap) =
        ∑ N : {N : Submodule ℝ E // N ∈ H},
          (K.comap N.val.subtype).principalAngleMultiset
            ((K.map T.toLinearMap).comap N.val.subtype) ∧
      (∑ N : {N : Submodule ℝ E // N ∈ H},
          realSchattenAngleBlockCost p.toReal (K.comap N.val.subtype)
            ((K.map T.toLinearMap).comap N.val.subtype)) ≤
        UnitarilyInvariantSeminorm.schatten ℝ E E p
          (LinearMap.id - T.toLinearMap) ^ p.toReal := by
  obtain ⟨H, hblocks, horth, hspan, hcost⟩ :=
    exists_real_schatten_angle_cost_lower_decomposition_with_of_skew_gradient p hp hp1 hp2
      (realPairSchattenCost p.toReal) (fun _ _ => min_le_left _ _) K T hmin
  exact ⟨H, hblocks, horth, hspan, principalAngleMultiset_of_finset_blocks K _ H horth hspan
    (fun i => (hblocks i.val i.property).2.2.2.2.1)
    (fun i => (hblocks i.val i.property).2.2.2.2.2.1), hcost⟩

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
