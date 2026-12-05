/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI gpt-6.2-sol
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Separation
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Analysis.OperatorIdeal.Family

/-! # Statement vocabulary for the standalone Davis–Kahan sine-theta challenge -/

public section

namespace DavisKahanStandalone

open scoped InnerProductSpace

universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E F G H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A symmetric operator ideal with rank-one normalization and Ky Fan
comparison whenever both gauges are finite. -/
structure NormalizedSymmetricOperatorIdealFamily (𝕜 : Type u) [RCLike 𝕜] where
  ideal : TauCeti.SymmetricOperatorIdealFamily.{u, v} 𝕜
  rankOneNormalization : ∀ {E F : Type v}
      [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
      {V : E →L[𝕜] F}, ‖V‖ = 1 → V.rank ≤ (1 : Cardinal) →
      (ideal.gauge V).toReal = 1
  kyFanDominanceWhereDefined :
    ∀ {E F E' F' : Type v}
      [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
      [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
      [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
      {A : E →L[𝕜] F} {B : E' →L[𝕜] F'},
      ideal.gauge A ≠ ⊤ → ideal.gauge B ≠ ⊤ →
      (∀ k, (A.kyFanGauge k : ℝ) ≤ (B.kyFanGauge k : ℝ)) →
      ideal.gauge A ≤ ideal.gauge B

/-- Ideal membership means that the extended gauge is finite. -/
abbrev NormalizedSymmetricOperatorIdealFamily.Mem
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜) (A : E →L[𝕜] F) : Prop :=
  N.ideal.gauge A ≠ ⊤

/-- The real norm value, used when the operator lies in the ideal. -/
noncomputable abbrev NormalizedSymmetricOperatorIdealFamily.gaugeReal
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜) (A : E →L[𝕜] F) : ℝ :=
  (N.ideal.gauge A).toReal

/-- The trial coordinate map preserves norms. Its residual identity holds on
the domain of the trial operator. -/
structure IsTrialResidual
    (A : E →ₗ.[𝕜] E) (A₀ : F →ₗ.[𝕜] F)
    (E₀ R : F →L[𝕜] E) : Prop where
  norm_eq : ∀ x, ‖E₀ x‖ = ‖x‖
  mapsDomain : ∀ x : A₀.domain, E₀ (x : F) ∈ A.domain
  residualEquation : ∀ x : A₀.domain,
    A ⟨E₀ (x : F), mapsDomain x⟩ - E₀ (A₀ x) = R (x : F)

/-- The exact coordinate maps are isometries onto complementary orthogonal
subspaces. The second intertwines the complementary operator with the ambient
operator on the complementary operator's domain. -/
structure IsExactSpectralDecomposition
    (A : E →ₗ.[𝕜] E) (Λ₁ : G →ₗ.[𝕜] G)
    (F₀ : H →L[𝕜] E) (F₁ : G →L[𝕜] E) : Prop where
  desired_norm_eq : ∀ x, ‖F₀ x‖ = ‖x‖
  complement_norm_eq : ∀ y, ‖F₁ y‖ = ‖y‖
  orthogonal : F₀.adjoint ∘L F₁ = 0
  complete : F₀ ∘L F₀.adjoint + F₁ ∘L F₁.adjoint = ContinuousLinearMap.id 𝕜 E
  mapsDomain : ∀ y : Λ₁.domain, F₁ (y : G) ∈ A.domain
  intertwines : ∀ y : Λ₁.domain,
    A ⟨F₁ (y : G), mapsDomain y⟩ = F₁ (Λ₁ y)

/-- The real spectrum outside the open interval widened by `δ`. -/
@[expose] def exterior (β α δ : ℝ) : Set ℝ := {x | x ≤ β - δ ∨ α + δ ≤ x}

/-- Separation by an interval and its exterior, or by two ordered form bounds.
Both orientations of each configuration are allowed. -/
inductive FormBoundedSylvesterGap
    (A : E →ₗ.[𝕜] E) (B : F →ₗ.[𝕜] F) (δ : ℝ) : Prop where
  | intervalExterior {β α : ℝ} (hβα : β ≤ α)
      (hgap : (A.realSpectrum ⊆ Set.Icc β α ∧ B.realSpectrum ⊆ exterior β α δ) ∨
        (B.realSpectrum ⊆ Set.Icc β α ∧ A.realSpectrum ⊆ exterior β α δ))
  | leftAboveRightBelow (c : ℝ)
      (hA : ∀ x : A.domain, (c + δ) * ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : E)⟫_𝕜)
      (hB : ∀ y : B.domain, RCLike.re ⟪B y, (y : F)⟫_𝕜 ≤ c * ‖(y : F)‖ ^ 2)
  | leftBelowRightAbove (c : ℝ)
      (hA : ∀ x : A.domain, RCLike.re ⟪A x, (x : E)⟫_𝕜 ≤ c * ‖(x : E)‖ ^ 2)
      (hB : ∀ y : B.domain, (c + δ) * ‖(y : F)‖ ^ 2 ≤ RCLike.re ⟪B y, (y : F)⟫_𝕜)

/-- The positive sine on trial coordinates, the modulus of `(I − F₀F₀*)E₀`. -/
@[expose] noncomputable def directedSine (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E) : F →L[𝕜] F :=
  ((ContinuousLinearMap.id 𝕜 E - F₀ ∘L F₀.adjoint) ∘L E₀).modulus

end DavisKahanStandalone
