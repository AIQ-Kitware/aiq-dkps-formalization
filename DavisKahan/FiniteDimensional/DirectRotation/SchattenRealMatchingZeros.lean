/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealMatching

/-!
# Removing zero-angle partners from real transport matchings

An edge incident to a zero angle has exactly the cost of leaving its
other endpoint unmatched. Remove all such edges simultaneously. The
resulting permutation is still involutive, fixes every zero vertex, and
has exactly the same cost. The sum proof pairs each vertex's contribution
with its original partner; this retains every repeated zero label.
-/

public section

noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open scoped ENNReal

theorem realSchattenPairWeight_zero_right (p theta : ℝ) (hp : 1 ≤ p) (htheta : 0 ≤ theta) :
    realSchattenPairWeight p theta 0 = realSingleSchattenCost p theta := by
  simp only [realSchattenPairWeight, max_eq_left htheta, min_eq_right htheta]
  exact realPairSchattenCost_zero p theta hp htheta

theorem realSchattenPairWeight_zero_left (p theta : ℝ) (hp : 1 ≤ p) (htheta : 0 ≤ theta) :
    realSchattenPairWeight p 0 theta = realSingleSchattenCost p theta := by
  rw [realSchattenPairWeight_comm]
  exact realSchattenPairWeight_zero_right p theta hp htheta

variable {ι : Type*}

/-- Fix both endpoints of every edge incident to a zero angle. -/
@[expose]
def realZeroStrippedPartner (theta : ι → ℝ) (s : Equiv.Perm ι) (i : ι) : ι := by
  classical
  exact if theta i = 0 ∨ theta (s i) = 0 then i else s i

/-- Simultaneously removing the zero-angle edges leaves an involution. -/
theorem realZeroStrippedPartner_involutive (theta : ι → ℝ) (s : Equiv.Perm ι)
    (hs : Function.Involutive s) : Function.Involutive (realZeroStrippedPartner theta s) := by
  classical
  intro i
  by_cases hi : theta i = 0
  · simp [realZeroStrippedPartner, hi]
  · by_cases hsi : theta (s i) = 0
    · simp [realZeroStrippedPartner, hi, hsi]
    · simp [realZeroStrippedPartner, hi, hsi, hs i]

/-- The zero-stripped matching as an actual permutation. -/
@[expose]
def realZeroStrippedMatching (theta : ι → ℝ) (s : Equiv.Perm ι)
    (hs : Function.Involutive s) : Equiv.Perm ι :=
  Function.Involutive.toPerm _ (realZeroStrippedPartner_involutive theta s hs)

@[simp] theorem realZeroStrippedMatching_apply (theta : ι → ℝ) (s : Equiv.Perm ι)
    (hs : Function.Involutive s) (i : ι) :
    realZeroStrippedMatching theta s hs i = realZeroStrippedPartner theta s i := rfl

theorem realZeroStrippedMatching_involutive (theta : ι → ℝ) (s : Equiv.Perm ι)
    (hs : Function.Involutive s) : Function.Involutive (realZeroStrippedMatching theta s hs) :=
  realZeroStrippedPartner_involutive theta s hs

/-- Every zero vertex becomes unmatched. -/
theorem realZeroStrippedMatching_fixes_zero (theta : ι → ℝ) (s : Equiv.Perm ι)
    (hs : Function.Involutive s) (i : ι) (hi : theta i = 0) :
    realZeroStrippedMatching theta s hs i = i := by
  simp [realZeroStrippedPartner, hi]

private theorem cost_zeroStripped_eq [Fintype ι] (theta : ι → ℝ)
    (c : ι → ℝ) (w : ι → ι → ℝ) (s : Equiv.Perm ι) (hs : Function.Involutive s) :
    WeightedInvolution.cost c w (realZeroStrippedMatching theta s hs) =
      WeightedInvolution.cost c (fun i j =>
        if theta i = 0 ∨ theta j = 0 then c i + c j else w i j) s := by
  classical
  let S := realZeroStrippedMatching theta s hs
  let a (i : ι) := if S i = i then c i else w i (S i) / 2
  let b (i : ι) := if s i = i then c i else
    (if theta i = 0 ∨ theta (s i) = 0 then c i + c (s i) else w i (s i)) / 2
  have hpair (i : ι) : a i + a (s i) = b i + b (s i) := by
    by_cases hfixed : s i = i
    · simp [a, b, S, realZeroStrippedPartner, hfixed]
    · have hreverse : i ≠ s i := Ne.symm hfixed
      by_cases hz : theta i = 0 ∨ theta (s i) = 0
      · have hz' : theta (s i) = 0 ∨ theta i = 0 := hz.symm
        simp only [a, b, S, realZeroStrippedMatching_apply, realZeroStrippedPartner, hs i,
          hz, hz', hfixed, hreverse, ite_true, ite_false]
        ring
      · have hz' : ¬(theta (s i) = 0 ∨ theta i = 0) := fun h => hz h.symm
        simp only [a, b, S, realZeroStrippedMatching_apply, realZeroStrippedPartner, hs i,
          hz, hz', hfixed, hreverse, ite_false]
  have hdouble : (∑ i, a i) + (∑ i, a i) = (∑ i, b i) + (∑ i, b i) := by
    calc
      _ = ∑ i, (a i + a (s i)) := by rw [Finset.sum_add_distrib, Equiv.sum_comp s]
      _ = ∑ i, (b i + b (s i)) := Finset.sum_congr rfl (fun i _ => hpair i)
      _ = _ := by rw [Finset.sum_add_distrib, Equiv.sum_comp s]
  rw [WeightedInvolution.cost_eq_sum, WeightedInvolution.cost_eq_sum]
  change (∑ i, a i) = ∑ i, b i
  linarith

/-- Stripping every zero-angle edge preserves the complete matching cost.
There is no restriction on the number or multiplicity of zero angles. -/
theorem realSchattenMatchingCost_zeroStripped [Fintype ι]
    (p : ℝ) (hp : 1 ≤ p) (theta : ι → ℝ) (htheta : ∀ i, 0 ≤ theta i)
    (s : Equiv.Perm ι) (hs : Function.Involutive s) :
    realSchattenMatchingCost p theta (realZeroStrippedMatching theta s hs) =
      realSchattenMatchingCost p theta s := by
  classical
  rw [realSchattenMatchingCost_eq_cost, realSchattenMatchingCost_eq_cost, cost_zeroStripped_eq,
    WeightedInvolution.cost_eq_sum, WeightedInvolution.cost_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : theta i = 0
  · simp [hi, realSingleSchattenCost_zero p (by linarith),
      realSchattenPairWeight_zero_left p _ hp (htheta _)]
  · by_cases hj : theta (s i) = 0
    · simp [hj, realSingleSchattenCost_zero p (by linarith),
        realSchattenPairWeight_zero_right p _ hp (htheta _)]
    · simp [hi, hj]

/-- Restricting a matching that fixes every zero label preserves its cost. -/
private theorem exists_positive_matching_cost_eq_of_fixes_zero [Fintype ι]
    (theta : ι → ℝ) (htheta : ∀ i, 0 ≤ theta i) (c : ι → ℝ) (w : ι → ι → ℝ)
    (hc : ∀ i, theta i = 0 → c i = 0)
    (s : Equiv.Perm ι) (hs : Function.Involutive s)
    (hfix : ∀ i, theta i = 0 → s i = i) :
    ∃ t : Equiv.Perm {i // 0 < theta i}, Function.Involutive t ∧
      WeightedInvolution.cost (fun i : {i // 0 < theta i} => c i.val)
        (fun i j => w i.val j.val) t = WeightedInvolution.cost c w s := by
  classical
  have hpos (i : ι) : 0 < theta (s i) ↔ 0 < theta i := by
    constructor
    · intro hpositive
      by_contra hnot
      have hz : theta i = 0 := le_antisymm (le_of_not_gt hnot) (htheta i)
      rw [hfix i hz, hz] at hpositive
      exact (lt_irrefl _) hpositive
    · intro hpositive
      by_contra hnot
      have hz : theta (s i) = 0 := le_antisymm (le_of_not_gt hnot) (htheta (s i))
      have heq : s i = i := s.injective (hfix (s i) hz)
      rw [heq] at hz
      exact (ne_of_gt hpositive) hz
  let t := s.subtypePerm (p := fun i => 0 < theta i) hpos
  have ht : Function.Involutive t := by
    intro i
    exact Subtype.ext (hs i.val)
  refine ⟨t, ht, ?_⟩
  let a (i : ι) := if s i = i then c i else w i (s i) / 2
  have hzero (i : {i // ¬0 < theta i}) : a i.val = 0 := by
    have hz : theta i.val = 0 := le_antisymm (le_of_not_gt i.property) (htheta i.val)
    simp [a, hfix i.val hz, hc i.val hz]
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < theta i) a
  rw [Finset.sum_eq_zero (fun i _ => hzero i), add_zero] at hsplit
  rw [WeightedInvolution.cost_eq_sum, WeightedInvolution.cost_eq_sum, ← hsplit]
  apply Finset.sum_congr rfl
  intro i _
  simp only [t, Equiv.Perm.subtypePerm_apply, Subtype.ext_iff, a]

/-- A zero-angle vertex can be discarded when its singleton cost vanishes
and splitting any incident edge into singletons can only lower its cost. -/
theorem exists_weighted_matching_cost_le_on_positive [Fintype ι]
    (theta : ι → ℝ) (htheta : ∀ i, 0 ≤ theta i) (c : ι → ℝ) (w : ι → ι → ℝ)
    (hc : ∀ i, theta i = 0 → c i = 0)
    (hw : ∀ i j, theta i = 0 ∨ theta j = 0 → c i + c j ≤ w i j)
    (s : Equiv.Perm ι) (hs : Function.Involutive s) :
    ∃ t : Equiv.Perm {i // 0 < theta i}, Function.Involutive t ∧
      WeightedInvolution.cost (fun i : {i // 0 < theta i} => c i.val)
        (fun i j => w i.val j.val) t ≤ WeightedInvolution.cost c w s := by
  classical
  let S := realZeroStrippedMatching theta s hs
  obtain ⟨t, ht, hcost⟩ := exists_positive_matching_cost_eq_of_fixes_zero theta htheta c w hc S
    (realZeroStrippedMatching_involutive theta s hs) (realZeroStrippedMatching_fixes_zero theta s hs)
  refine ⟨t, ht, ?_⟩
  rw [hcost, show S = realZeroStrippedMatching theta s hs from rfl, cost_zeroStripped_eq,
    WeightedInvolution.cost_eq_sum, WeightedInvolution.cost_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hsfix : s i = i
  · simp [hsfix]
  · by_cases hz : theta i = 0 ∨ theta (s i) = 0
    · simpa only [hsfix, ite_false, hz, ite_true] using div_le_div_of_nonneg_right (hw i (s i) hz)
        (show (0 : ℝ) ≤ 2 by norm_num)
    · simp [hsfix, hz]

/-- Every matching on nonnegative angles has an equal-cost matching on
the labelled strictly positive angles. The zero labels are removed only
after stripping their incident edges, so positive partners become
unmatched and keep exactly their original full edge cost. -/
theorem exists_positive_matching_cost_eq [Fintype ι]
    (p : ℝ) (hp : 1 ≤ p) (theta : ι → ℝ) (htheta : ∀ i, 0 ≤ theta i)
    (s : Equiv.Perm ι) (hs : Function.Involutive s) :
    ∃ t : Equiv.Perm {i // 0 < theta i}, Function.Involutive t ∧
      realSchattenMatchingCost p (fun i : {i // 0 < theta i} => theta i.val) t =
        realSchattenMatchingCost p theta s := by
  let S := realZeroStrippedMatching theta s hs
  obtain ⟨t, ht, hcost⟩ := exists_positive_matching_cost_eq_of_fixes_zero theta htheta
    (fun i => realSingleSchattenCost p (theta i)) (fun i j => realSchattenPairWeight p (theta i) (theta j))
    (fun i hi => by simp [hi, realSingleSchattenCost_zero p (by linarith)]) S
    (realZeroStrippedMatching_involutive theta s hs) (realZeroStrippedMatching_fixes_zero theta s hs)
  refine ⟨t, ht, ?_⟩
  calc
    _ = realSchattenMatchingCost p theta S := by
      simpa only [realSchattenMatchingCost_eq_cost] using hcost
    _ = _ := realSchattenMatchingCost_zeroStripped p hp theta htheta s hs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- Every ambient real transporter dominates an actual matching on its
labelled strictly positive principal angles. Zero and common ambient
directions have been removed with no loss of cost in the certificate.
The pair weight includes both determinant classes. -/
theorem exists_positive_matching_cost_le_real_transport
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (K : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E) :
    let theta : Fin (Module.finrank ℝ K) → ℝ :=
      fun j => K.principalAngles (K.map T.toLinearMap) j
    ∃ s : Equiv.Perm {j // 0 < theta j}, Function.Involutive s ∧
      realSchattenMatchingCost p.toReal (fun j : {j // 0 < theta j} => theta j.val) s ≤
        UnitarilyInvariantSeminorm.schatten ℝ E E p
          (LinearMap.id - T.toLinearMap) ^ p.toReal := by
  dsimp only
  obtain ⟨s, hs, hbound⟩ := exists_matching_cost_le_real_transport p hp hp1 hp2 K T
  obtain ⟨t, ht, hcost⟩ := exists_positive_matching_cost_eq p.toReal hp1.le
    (fun j : Fin (Module.finrank ℝ K) => K.principalAngles (K.map T.toLinearMap) j)
    (fun j => K.principalAngles_nonneg (K.map T.toLinearMap) j) s hs
  exact ⟨t, ht, hcost.trans_le hbound⟩

/-- Global matching lower bound on strictly positive original principal
angles, with repetitions as separate vertices and no assumption on the
competitor beyond real orthogonality. -/
theorem realSchattenPositiveMatchingMinimum_le_transport
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hp1 : 1 < p.toReal) (hp2 : p.toReal < 2)
    (K : Submodule ℝ E) (T : E ≃ₗᵢ[ℝ] E) :
    let theta : Fin (Module.finrank ℝ K) → ℝ :=
      fun j => K.principalAngles (K.map T.toLinearMap) j
    realSchattenMatchingMinimum p.toReal (fun j : {j // 0 < theta j} => theta j.val) ≤
      UnitarilyInvariantSeminorm.schatten ℝ E E p
        (LinearMap.id - T.toLinearMap) ^ p.toReal := by
  obtain ⟨s, hs, hbound⟩ := exists_positive_matching_cost_le_real_transport p hp hp1 hp2 K T
  exact (realSchattenMatchingMinimum_le _ _ s hs).trans hbound

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
