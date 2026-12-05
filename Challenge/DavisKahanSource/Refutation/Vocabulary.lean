/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Finite
public import TauCeti.Analysis.InnerProductSpace.Projection.Acute.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

/-! # The canonical rotation and the trace-norm counterexample -/

public section
noncomputable section

namespace DavisKahanStandalone

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- For an acute pair, the direct rotation is the polar factor of
`P_V P_U + P_{Vᗮ} P_{Uᗮ}`. -/
@[expose] def directRotation (U V : Submodule ℝ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] : E →ₗ[ℝ] E :=
  (V.starProjection.toLinearMap ∘ₗ U.starProjection.toLinearMap +
    Vᗮ.starProjection.toLinearMap ∘ₗ Uᗮ.starProjection.toLinearMap).polarFactor

/-- The finite real transcription of the printed Proposition 4.4. -/
@[expose] def DavisKahanProposition4_4_Finite : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection],
    U.IsAcute V → U.principalAngles V 0 ≤ Real.pi / 3 →
    ∀ (W : E ≃ₗᵢ[ℝ] E), U.map W.toLinearMap = V →
      ∀ (N : TauCeti.UnitarilyInvariantSeminorm ℝ E E),
        N (LinearMap.id - directRotation U V) ≤ N (LinearMap.id - W.toLinearMap)

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Ortho4 := E4 ≃ₗᵢ[ℝ] E4

/-- The trace norm of the full displacement on the four-dimensional ambient space. -/
@[expose] def traceDisplacement (W : E4 →ₗ[ℝ] E4) : ℝ :=
  (LinearMap.id - W).kyFanSum 4

/-- The exhibited trace-norm counterexample, including global optimality. -/
@[expose] def DirectRotationTraceNormCounterexample : Prop :=
  ∀ (theta : ℝ), 0 < theta → theta < Real.pi / 2 →
    ∃ (U V : Submodule ℝ E4) (W : Ortho4),
      U.IsAcute V ∧ Module.finrank ℝ U = 2 ∧ Module.finrank ℝ V = 2 ∧
      U.map W.toLinearMap = V ∧
      U.principalAngles V 0 = theta ∧ U.principalAngles V 1 = theta ∧
      traceDisplacement W.toLinearMap = 4 * Real.sin theta ∧
      traceDisplacement (directRotation U V) = 8 * Real.sin (theta / 2) ∧
      traceDisplacement W.toLinearMap < traceDisplacement (directRotation U V) ∧
      ∀ Z : Ortho4, U.map Z.toLinearMap = V →
        traceDisplacement W.toLinearMap ≤ traceDisplacement Z.toLinearMap

end DavisKahanStandalone
