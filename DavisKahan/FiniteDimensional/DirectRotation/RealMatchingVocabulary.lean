/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-6.2
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.SchattenRealMatchingWeights
public import ForTauCeti.Analysis.InnerProductSpace.SchattenExponentContinuity

/-!
# Journal matching statement vocabulary

The positive angle labels retain multiplicity. The cost set is the image of
all unitary (real orthogonal) conjugations carrying the source projection to
the target projection, under the Schatten singular-value power sum of I-W.
No determinant restriction is imposed. Neither global matching endpoint is
imported here.
-/
public section
noncomputable section

namespace TauCeti.DavisKahan.FiniteDimensional.RealTransport

open SchattenPhaseTransition Set Filter
open scoped ENNReal Topology

section NuclearCosts

variable {ι : Type*} [Fintype ι]

/-- Closed positive-class nuclear cost for a pair of principal angles. -/
@[expose]
def realNuclearPairWeight (theta psi : ℝ) : ℝ :=
  4 * Real.sin ((theta+psi)/2)

theorem realNuclearPairWeight_comm (theta psi : ℝ) :
    realNuclearPairWeight theta psi = realNuclearPairWeight psi theta := by
  simp only [realNuclearPairWeight, add_comm]

/-- Literal closed real nuclear matching cost. Fixed vertices use the
one-angle canonical/reflection minimum; edges use `4*sin((theta+psi)/2)`. -/
@[expose] def realNuclearMatchingCost (theta : ι → ℝ) (s : Equiv.Perm ι) : ℝ := by
  classical
  exact ∑ i, if s i = i then min (4*Real.sin (theta i/2)) 2
    else realNuclearPairWeight (theta i) (theta (s i))/2

/-- The closed nuclear cost is an instance of the common weighted cost,
with the canonical/reflection singleton minimum. -/
theorem realNuclearMatchingCost_eq_cost (theta : ι → ℝ) (s : Equiv.Perm ι) :
    realNuclearMatchingCost theta s = WeightedInvolution.cost
      (fun i => min (4 * Real.sin (theta i / 2)) 2)
      (fun i j => realNuclearPairWeight (theta i) (theta j)) s := by
  classical
  rw [realNuclearMatchingCost, WeightedInvolution.cost_eq_sum]

/-- The closed finite nuclear matching problem on a labelled angle list. -/
@[expose] def realNuclearMatchingMinimum (theta : ι → ℝ) : ℝ :=
  (realSchattenMatchings ι).inf' (realSchattenMatchings_nonempty ι)
    (realNuclearMatchingCost theta)

end NuclearCosts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The positive principal angles, indexed by their original labels so
equal positive angles retain their multiplicities. -/
@[expose] def positivePrincipalAngles (K L : Submodule ℝ E)
    (j : {j : Fin (Module.finrank ℝ K) // 0 < K.principalAngles L j}) : ℝ :=
  K.principalAngles L j.val

/-- The actual displacement operators of the entire real orthogonal
transport fiber. This includes all determinant classes and all mixing. -/
@[expose] def realTransportDisplacements (K L : Submodule ℝ E) : Set (E →L[ℝ] E) :=
  (fun W : E →L[ℝ] E => 1-W) ''
    {W | W ∈ unitary (E →L[ℝ] E) ∧ W * K.starProjection * star W = L.starProjection}

/-- All Schatten power costs of real orthogonal transports from `K` onto `L`,
for finite exponents `p ≥ 1`. Sum the displacement singular values raised to `p`. -/
@[expose] def realTransportCosts (p : ℝ) (K L : Submodule ℝ E) : Set ℝ :=
  singularValuePowerSum p '' realTransportDisplacements K L

end TauCeti.DavisKahan.FiniteDimensional.RealTransport
