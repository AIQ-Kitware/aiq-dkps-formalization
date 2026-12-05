/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.Compact

/-!
# The monotone phase-rectangle reduction for real two-angle transport

Folding the phase rectangle gives a larger rotation phase at least `h+d`
and a phase sum at least `2*h`. These are the two angular bounds needed to
dominate a competitor by a point on the edge `(h,delta)`, `d ≤ delta ≤ h`.
The explicit choice `delta = max d (h - beta)` uses only the smaller folded
phase `beta` and works for nondecreasing penalties and endpoint angles.

This is the scalar optimization step of the unrestricted four-dimensional
formula. It does not assume convexity or differentiability of a penalty.
-/

public section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

/-- Multiplying an acute cosine by an arbitrary rotation cosine fills the
reflected phase interval. Both the inverse-cosine identity and interval
bounds are supplied, including the zero-amplitude endpoint. -/
theorem arccos_cos_mul_cos_data (h s : ℝ) (hh : h ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.cos (Real.arccos (Real.cos h * Real.cos s)) = Real.cos h * Real.cos s ∧
      Real.arccos (Real.cos h * Real.cos s) ∈ Set.Icc h (Real.pi - h) := by
  have hc : 0 ≤ Real.cos h := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hh.1, Real.pi_pos], hh.2⟩
  have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos s) hc
  have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one s) hc
  have hcos : Real.arccos (Real.cos h) = h :=
    Real.arccos_cos hh.1 (by linarith [hh.2, Real.pi_pos])
  refine ⟨Real.cos_arccos (by nlinarith [Real.cos_le_one h])
    (by nlinarith [Real.cos_le_one h]), ?_, ?_⟩
  · simpa only [mul_one, hcos] using Real.arccos_le_arccos hhi
  · have hbound := Real.arccos_le_arccos hlo
    simpa only [mul_neg_one, Real.arccos_neg, hcos] using hbound

/-- The two angular bounds suffice for coordinatewise domination by a
pair on the edge with phase sum `2*h`. -/
theorem exists_edge_phases_le_of_angular_bounds
    (h d a b : ℝ) (hdh : d ≤ h) (hb : 0 ≤ b)
    (ha : h + d ≤ a) (hsum : 2*h ≤ a+b) :
    ∃ delta ∈ Set.Icc d h, h + delta ≤ a ∧ h - delta ≤ b := by
  let delta := max d (h - b)
  refine ⟨delta, ⟨le_max_left _ _, max_le hdh (sub_le_self _ hb)⟩, ?_, ?_⟩
  · have hle : delta ≤ a - h := max_le (by linarith) (by linarith)
    linarith
  · have hle : h - b ≤ delta := le_max_right _ _
    linarith

private theorem angular_bounds_of_sum_le_pi
    (h d x y : ℝ) (hd : 0 ≤ d) (hdh : d ≤ h)
    (hx : h ≤ x) (hy : d ≤ y) (hxy : x + y ≤ Real.pi) :
    x+y ∈ Set.Icc 0 Real.pi ∧ |x-y| ∈ Set.Icc 0 (x+y) ∧
      h+d ≤ x+y ∧ 2*h ≤ (x+y)+|x-y| := by
  have hx0 : 0 ≤ x := hd.trans (hdh.trans hx)
  have hy0 : 0 ≤ y := hd.trans hy
  refine ⟨⟨add_nonneg hx0 hy0, hxy⟩, ⟨abs_nonneg _, ?_⟩, add_le_add hx hy, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · have hdiff := le_abs_self (x-y)
    linarith

/-- The folded rotation phases from a phase rectangle are ordered and obey
the operator- and trace-norm logarithmic inequalities. -/
theorem phase_rectangle_angular_bounds
    (h d x y : ℝ) (hd : 0 ≤ d) (hdh : d ≤ h)
    (hx : x ∈ Set.Icc h (Real.pi - h))
    (hy : y ∈ Set.Icc d (Real.pi - d)) :
    let a := min (x+y) (2*Real.pi-x-y)
    a ∈ Set.Icc 0 Real.pi ∧ |x-y| ∈ Set.Icc 0 a ∧
      h+d ≤ a ∧ 2*h ≤ a+|x-y| := by
  dsimp only
  by_cases hxy : x+y ≤ Real.pi
  · rw [min_eq_left (by linarith : x+y ≤ 2*Real.pi-x-y)]
    exact angular_bounds_of_sum_le_pi h d x y hd hdh hx.1 hy.1 hxy
  · rw [min_eq_right (by linarith : 2*Real.pi-x-y ≤ x+y)]
    have h := angular_bounds_of_sum_le_pi h d (Real.pi-x) (Real.pi-y) hd hdh
      (by linarith [hx.2]) (by linarith [hy.2]) (by linarith)
    rw [show (Real.pi-x)+(Real.pi-y) = 2*Real.pi-x-y by ring,
      show (Real.pi-x)-(Real.pi-y) = y-x by ring, abs_sub_comm y x] at h
    exact h

/-- Every folded phase-rectangle cost is bounded below by an edge cost. -/
theorem exists_edge_dominating_phase_rectangle
    (phi : ℝ → ℝ) (hphi : MonotoneOn phi (Set.Icc 0 Real.pi))
    (h d x y : ℝ) (hd : 0 ≤ d) (hdh : d ≤ h) (hh : h ≤ Real.pi / 2)
    (hx : x ∈ Set.Icc h (Real.pi - h))
    (hy : y ∈ Set.Icc d (Real.pi - d)) :
    ∃ delta ∈ Set.Icc d h,
      phi (h + delta) + phi (h - delta) ≤
        phi (min (x + y) (2 * Real.pi - x - y)) + phi |x - y| := by
  obtain ⟨ha, hb, hfirst, hsum⟩ := phase_rectangle_angular_bounds h d x y hd hdh hx hy
  obtain ⟨delta, hdelta, hlo, hhi⟩ :=
    exists_edge_phases_le_of_angular_bounds h d _ _ hdh hb.1 hfirst hsum
  refine ⟨delta, hdelta, add_le_add ?_ ?_⟩
  · exact hphi ⟨by linarith [hdelta.1], by linarith [hdelta.2]⟩ ha hlo
  · exact hphi ⟨by linarith [hdelta.2], by linarith [hdelta.1, Real.pi_pos]⟩
      ⟨hb.1, hb.2.trans ha.2⟩ hhi

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
