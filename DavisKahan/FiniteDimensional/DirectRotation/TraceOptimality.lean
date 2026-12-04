/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import DavisKahan.FiniteDimensional.DirectRotation.CounterexampleImplication
public import DavisKahan.FiniteDimensional.DirectRotation.TraceRatio

/-!
# Trace-norm optimality of the real four-dimensional competitor

The projection difference in the parameterized real example has scalar
square, `(P_U - P_V)^2 = sin(theta)^2 I`.  This identifies each of its
four singular values without appealing to a general CS decomposition.
The projection-displacement lower bound then proves that the explicit
orthogonal competitor globally minimizes the trace norm, not merely that
it beats the canonical direct rotation.
-/

public section

namespace TauCeti
namespace DavisKahan.FiniteDimensional
namespace SmallAngleCounterexample

open scoped InnerProductSpace
open Module (finrank)
open ShortRotationCounterexample (E4 U4 projection_U4_coord)

noncomputable section

private theorem circle (theta : ℝ) :
    Real.cos theta ^ 2 + Real.sin theta ^ 2 = 1 := by
  nlinarith [Real.sin_sq_add_cos_sq theta]

/-- Coordinate form of the projection difference in the two-plane family. -/
theorem projectionDifference_coord (theta : ℝ) (x : E4) (i : Fin 4) :
    ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) x) i =
      if i = 0 then Real.sin theta ^ 2 * x 0 -
          Real.sin theta * Real.cos theta * x 3
      else if i = 1 then Real.sin theta ^ 2 * x 1 +
          Real.sin theta * Real.cos theta * x 2
      else if i = 2 then -(Real.sin theta ^ 2 * x 2) +
          Real.sin theta * Real.cos theta * x 1
      else -(Real.sin theta ^ 2 * x 3) -
          Real.sin theta * Real.cos theta * x 0 := by
  simp only [LinearMap.sub_apply]
  have hcircle := circle theta
  fin_cases i
  · simp [projection_U4_coord, projection_V4_coord];
      linear_combination -(x 0) * hcircle
  · simp [projection_U4_coord, projection_V4_coord];
      linear_combination -(x 1) * hcircle
  · simp [projection_U4_coord, projection_V4_coord]; ring
  · simp [projection_U4_coord, projection_V4_coord]; ring

/-- Squaring the projection difference gives `sin(theta)^2` times the identity.
The identity holds for arbitrary real `theta`, independently of acuteness. -/
theorem projectionDifference_sq (theta : ℝ) :
    (U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) ∘ₗ
        (U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) =
      Real.sin theta ^ 2 • (LinearMap.id : E4 →ₗ[ℝ] E4) := by
  apply LinearMap.ext
  intro x
  ext i
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  have hcircle := circle theta
  -- Rewrite the *outer* projector difference before expanding its argument.
  -- A broad `simp` unfolds the map subtraction first and hides the coordinate lemma.
  have h0 (z : E4) :
      ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) z) 0 =
        Real.sin theta ^ 2 * z 0 - Real.sin theta * Real.cos theta * z 3 := by
    simpa using projectionDifference_coord theta z 0
  have h1 (z : E4) :
      ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) z) 1 =
        Real.sin theta ^ 2 * z 1 + Real.sin theta * Real.cos theta * z 2 := by
    simpa using projectionDifference_coord theta z 1
  have h2 (z : E4) :
      ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) z) 2 =
        -(Real.sin theta ^ 2 * z 2) + Real.sin theta * Real.cos theta * z 1 := by
    simpa using projectionDifference_coord theta z 2
  have h3 (z : E4) :
      ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) z) 3 =
        -(Real.sin theta ^ 2 * z 3) - Real.sin theta * Real.cos theta * z 0 := by
    simpa using projectionDifference_coord theta z 3
  -- Prove the four scalar identities at literal indices before applying
  -- coordinate extensionality.  Rewriting under `fin_cases` otherwise leaves
  -- elaborator-generated `Fin` indices that do not match `h0` through `h3`.
  have hsq0 :
      ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap)
        ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) x)) 0 =
        Real.sin theta ^ 2 * x 0 := by
    rw [h0, h0 x, h3 x]
    linear_combination (Real.sin theta ^ 2 * x 0) * hcircle
  have hsq1 :
      ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap)
        ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) x)) 1 =
        Real.sin theta ^ 2 * x 1 := by
    rw [h1, h1 x, h2 x]
    linear_combination (Real.sin theta ^ 2 * x 1) * hcircle
  have hsq2 :
      ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap)
        ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) x)) 2 =
        Real.sin theta ^ 2 * x 2 := by
    rw [h2, h2 x, h1 x]
    linear_combination (Real.sin theta ^ 2 * x 2) * hcircle
  have hsq3 :
      ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap)
        ((U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) x)) 3 =
        Real.sin theta ^ 2 * x 3 := by
    rw [h3, h3 x, h0 x]
    linear_combination (Real.sin theta ^ 2 * x 3) * hcircle
  fin_cases i
  · simpa using hsq0
  · simpa using hsq1
  · simpa using hsq2
  · simpa using hsq3

/-- The projector difference is self-adjoint, so the same scalar identity
holds for its Gram operator. -/
theorem gram_projectionDifference (theta : ℝ) :
    (U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap).adjoint ∘ₗ
        (U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap) =
      Real.sin theta ^ 2 • (LinearMap.id : E4 →ₗ[ℝ] E4) := by
  rw [map_sub, (Submodule.starProjection_isSymmetric _).adjoint_eq,
      (Submodule.starProjection_isSymmetric _).adjoint_eq]
  exact projectionDifference_sq theta

/-- Every singular value of the projector difference is `sin(theta)` when
that sine is nonnegative. -/
theorem singularValues_projectionDifference (theta : ℝ)
    (hs : 0 ≤ Real.sin theta) (j : Fin 4) :
    (U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap).singularValues (j :
        ℕ) =
      Real.sin theta := by
  let D : E4 →ₗ[ℝ] E4 := U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap
  have hfr : finrank ℝ E4 = 4 := finrank_euclideanSpace_fin
  have heig := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    D.isSymmetric_adjoint_comp_self hfr (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (μ := fun _ => Real.sin theta ^ 2) (fun _ _ _ => le_rfl)
    (fun i => by
      rw [show D.adjoint ∘ₗ D = Real.sin theta ^ 2 • LinearMap.id from
        gram_projectionDifference theta]
      simp)
  rw [D.singularValues_of_lt hfr j.isLt, congrFun heig ⟨(j : ℕ), j.isLt⟩]
  exact Real.sqrt_sq hs

/-- The exact trace norm of the difference of the two rank-two projections. -/
theorem kyFanSum_projectionDifference (theta : ℝ) (hs : 0 ≤ Real.sin theta) :
    (U4.starProjection.toLinearMap - ((V4 theta)).starProjection.toLinearMap).kyFanSum 4 =
      4 * Real.sin theta := by
  rw [LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_four]
  rw [singularValues_projectionDifference theta hs 0,
    singularValues_projectionDifference theta hs 1,
    singularValues_projectionDifference theta hs 2,
    singularValues_projectionDifference theta hs 3]
  ring

/-- Every admissible orthogonal transport incurs trace displacement of at
least `4 sin(theta)`. -/
theorem traceDisplacement_lower_bound (theta : ℝ) (hs : 0 ≤ Real.sin theta)
    (W : E4 ≃ₗᵢ[ℝ] E4) (hmap : U4.map W.toLinearMap = V4 theta) :
    4 * Real.sin theta ≤ (LinearMap.id - W.toLinearMap).kyFanSum 4 := by
  rw [← kyFanSum_projectionDifference theta hs]
  exact projectionDifference_kyFanSum_le_displacement U4 (V4 theta) W hmap 4

/-- The explicit competitor attains the global trace lower bound. -/
theorem Wequiv_traceMinimizer (theta : ℝ) (hs : 0 ≤ Real.sin theta)
    (W : E4 ≃ₗᵢ[ℝ] E4) (hmap : U4.map W.toLinearMap = V4 theta) :
    (LinearMap.id - (Wequiv theta).toLinearMap).kyFanSum 4 ≤
      (LinearMap.id - W.toLinearMap).kyFanSum 4 := by
  rw [kyFanSum_displacement_W theta hs]
  exact traceDisplacement_lower_bound theta hs W hmap

/-- An attained minimum, specified without a compactness argument or an
abstract minimization operator. -/
theorem exists_traceMinimizer (theta : ℝ) (hs : 0 ≤ Real.sin theta) :
    ∃ W : E4 ≃ₗᵢ[ℝ] E4,
      U4.map W.toLinearMap = V4 theta ∧
      (LinearMap.id - W.toLinearMap).kyFanSum 4 = 4 * Real.sin theta ∧
      ∀ Z : E4 ≃ₗᵢ[ℝ] E4, U4.map Z.toLinearMap = V4 theta →
        (LinearMap.id - W.toLinearMap).kyFanSum 4 ≤
          (LinearMap.id - Z.toLinearMap).kyFanSum 4 := by
  refine ⟨Wequiv theta, rfl, kyFanSum_displacement_W theta hs, ?_⟩
  intro Z hZ
  exact Wequiv_traceMinimizer theta hs Z hZ

/-- At each prescribed small positive angle, the exact trace minimum and
canonical displacement achieve the `sec(theta/2)` ratio. -/
theorem directTrace_sharpRatio (theta : ℝ)
    (h0 : 0 < theta) (h1 : theta < Real.pi / 2) :
    Real.cos (theta / 2) *
      (LinearMap.id -
        (directRotation U4 (V4 theta)
          (acute theta (cos_pos theta h0 h1))).toLinearMap).kyFanSum 4 =
      4 * Real.sin theta := by
  rw [cos_half_mul_directTrace_eq_competitorTrace theta h0 h1]
  exact kyFanSum_displacement_W theta
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])).le

/-- Journal statement of the counterexample, independent of its construction.
Every positive acute angle admits two real planes with those principal angles;
the competitor attains the global trace minimum and beats the direct rotation. -/
theorem directRotation_traceNorm_counterexample
    (theta : ℝ) (hpos : 0 < theta) (hangle : theta < Real.pi / 2) :
    ∃ (U V : Submodule ℝ E4) (hUV : Submodule.IsAcute U V) (W : Ortho4),
      Module.finrank ℝ U = 2 ∧ Module.finrank ℝ V = 2 ∧
      U.map W.toLinearMap = V ∧
      U.principalAngles V 0 = theta ∧ U.principalAngles V 1 = theta ∧
      traceDisplacement W = 4 * Real.sin theta ∧
      traceDisplacement (directRotation U V hUV) = 8 * Real.sin (theta / 2) ∧
      traceDisplacement W < traceDisplacement (directRotation U V hUV) ∧
      ∀ Z : Ortho4, U.map Z.toLinearMap = V →
        traceDisplacement W ≤ traceDisplacement Z := by
  classical
  have hc := cos_pos theta hpos hangle
  have hs : 0 ≤ Real.sin theta :=
    (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).le
  let f : Fin 2 → E4 := fun j =>
    EuclideanSpace.single (Fin.castLE (by decide : 2 ≤ 4) j) 1
  have hon : Orthonormal ℝ f := by
    have hall : Orthonormal ℝ (fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)) :=
      EuclideanSpace.orthonormal_single
    exact hall.comp _ (Fin.castLE_injective (by decide : 2 ≤ 4))
  have hrange : Set.range f = {ShortRotationCounterexample.sv 0,
      ShortRotationCounterexample.sv 1} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [f, ShortRotationCounterexample.sv]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hU : Module.finrank ℝ U4 = 2 := by
    rw [ShortRotationCounterexample.U4, ← hrange,
      finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
  have hV : Module.finrank ℝ (V4 theta) = 2 :=
    ((Wequiv theta).toLinearEquiv.finrank_map_eq U4).trans hU
  have hchord : Real.sqrt (2 - 2 * Real.cos theta) = 2 * Real.sin (theta / 2) := by
    rw [Real.sin_half_eq_sqrt hpos.le (by linarith [Real.pi_pos])]
    rw [show (2 : ℝ) - 2 * Real.cos theta =
        (2 : ℝ) ^ 2 * ((1 - Real.cos theta) / 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  refine ⟨U4, V4 theta, acute theta hc, Wequiv theta, hU, hV, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using principalAngles_eq theta hpos hangle (0 : Fin 4) (by norm_num)
  · simpa using principalAngles_eq theta hpos hangle (1 : Fin 4) (by norm_num)
  · exact kyFanSum_displacement_W theta hs
  · change (LinearMap.id - (directRotation U4 (V4 theta) (acute theta hc)).toLinearMap).kyFanSum 4 = _
    rw [kyFanSum_displacement_R theta hc, hchord]
    ring
  · exact kyFanSum_lt theta hpos hangle
  · intro Z hZ
    exact Wequiv_traceMinimizer theta hs Z hZ

/-- The presentation theorem supplies exactly the named counterexample proposition. -/
theorem directRotation_traceNorm_counterexample_spec : DirectRotationTraceNormCounterexample :=
  directRotation_traceNorm_counterexample

/-- Proposition 4.4 is refuted by the parameterized counterexample displayed in the journal. -/
theorem journal_not_proposition4_4 : ¬ DavisKahanProposition4_4_Finite.{0} :=
  directRotation_traceNorm_counterexample_implies_not_proposition4_4
    directRotation_traceNorm_counterexample_spec

end
end SmallAngleCounterexample
end DavisKahan.FiniteDimensional
end TauCeti
