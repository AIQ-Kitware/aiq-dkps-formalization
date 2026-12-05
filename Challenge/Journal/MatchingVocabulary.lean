/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

/-! # Statement vocabulary for real orthogonal transport matching -/

public section

noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Positive principal angles indexed by their original labels, preserving multiplicity. -/
@[expose] def positivePrincipalAngles (K L : Submodule ℝ E)
    (i : {i : Fin (Module.finrank ℝ K) // 0 < K.principalAngles L i}) : ℝ :=
  K.principalAngles L i.val

/-- The Schatten power sums of `I − W` over all orthogonal maps `W` carrying `K` onto `L`.
The transport condition is conjugacy of the orthogonal projections. -/
@[expose] def realTransportCosts (p : ℝ) (K L : Submodule ℝ E) : Set ℝ :=
  (fun A : E →L[ℝ] E => ∑ i : Fin (Module.finrank ℝ E), (A.singularValue i : ℝ) ^ p) ''
    ((fun W : E →L[ℝ] E => 1 - W) ''
      {W | W ∈ unitary (E →L[ℝ] E) ∧ W * K.starProjection * star W = L.starProjection})

variable {ι : Type*} [Fintype ι]

/-- A matching is an involutive permutation of the labels. It leaves unmatched labels fixed. -/
@[expose] def labelledMatchings (ι : Type*) [Fintype ι] : Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter (fun s => Function.Involutive s)

theorem labelledMatchings_nonempty (ι : Type*) [Fintype ι] : (labelledMatchings ι).Nonempty := by
  classical
  exact ⟨Equiv.refl ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩

/-- Count the singleton cost for each fixed label and half the pair cost at each paired label. -/
@[expose] def matchingMinimum (singleton : ι → ℝ) (pair : ι → ι → ℝ) : ℝ := by
  classical
  exact (labelledMatchings ι).inf' (labelledMatchings_nonempty ι)
    (fun s => ∑ i, if s i = i then singleton i else pair i (s i) / 2)

/-- The trace-norm matching minimum with explicit singleton and pair costs. -/
@[expose] def realNuclearMatchingMinimum (theta : ι → ℝ) : ℝ :=
  matchingMinimum (fun i => min (4 * Real.sin (theta i / 2)) 2)
    (fun i j => 4 * Real.sin ((theta i + theta j) / 2))

/-- The positive-determinant pair cost. Minimize the four singular-value powers
over the phase interval `[|theta - psi| / 2, (theta + psi) / 2]`. -/
@[expose] def realSchattenPairWeight (p theta psi : ℝ) : ℝ :=
  let h := (max theta psi + min theta psi) / 2
  let d := (max theta psi - min theta psi) / 2
  let chord (t : ℝ) := Real.sqrt (2 - 2 * Real.cos t)
  sInf ((fun t => 2 * (chord (h + t) ^ p + chord (h - t) ^ p)) '' Set.Icc d h)

/-- The real Schatten power matching minimum. A singleton may use a planar rotation
or reflection. A pair uses the positive-determinant cost; leaving its labels unmatched
supplies the singleton alternative. -/
@[expose] def realPositiveSchattenMatchingMinimum (p : ℝ) (theta : ι → ℝ) : ℝ :=
  matchingMinimum (fun i => min (2 * (2 * Real.sin (theta i / 2)) ^ p) ((2 : ℝ) ^ p))
    (fun i j => realSchattenPairWeight p (theta i) (theta j))

end DavisKahanStandalone
