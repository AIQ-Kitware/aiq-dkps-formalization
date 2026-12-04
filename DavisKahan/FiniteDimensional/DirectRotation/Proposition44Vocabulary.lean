/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.1-sol
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.QNorm

public section
namespace TauCeti.DavisKahan.FiniteDimensional

/-- **The transcribed Davis--Kahan Proposition 4.4**, in the finite-dimensional
specialization: over a real inner-product space, if the largest principal angle
is at most `π/3`, then the direct rotation minimizes *every* unitarily
invariant norm of the full displacement `1 - V`, over unitaries `V` carrying
`U` onto `V`.

This is a `Prop`-valued definition rather than a theorem because the assertion
is false; see `not_davisKahanProposition4_4_Finite`.  The `Submodule.IsAcute` hypothesis
is not an extra mathematical restriction: `Θ ≤ π/3` already excludes a right
principal angle, and acuteness is what the direct-rotation constructor
consumes. -/
@[expose] def DavisKahanProposition4_4_Finite : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (U V : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hacute : Submodule.IsAcute U V)
    (_hshort : Submodule.principalAngles U V 0 ≤ Real.pi / 3)
    (W : E ≃ₗᵢ[ℝ] E)
    (_hmap : U.map W.toLinearMap = V)
    (N : UnitarilyInvariantSeminorm ℝ E E),
      N (LinearMap.id - (directRotation U V hacute).toLinearMap) ≤
        N (LinearMap.id - W.toLinearMap)


end TauCeti.DavisKahan.FiniteDimensional
