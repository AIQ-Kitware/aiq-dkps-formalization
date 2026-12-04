/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-5.6 Sol
-/
module

public import DavisKahan.SinTheta.FrameFactorization
public import DavisKahan.Sylvester.Gap
public import DavisKahan.OperatorIdeal.NormalizedUnitaryInvariantNorm
public import DavisKahan.Geometry.Angle.OperatorAngleGeneric
public import ForTauCeti.Analysis.RCLike.ScalarTransportFunctionalCalculus

public section

open TauCeti.DavisKahan.Sylvester

/-!
# Statement vocabulary for the unbounded sine-theta theorem

The trial and exact coordinate predicates and the positive directed sine
operator are shared by the production proof and the independent journal
Comparator statement. This module does not import the headline inequality.
-/
namespace TauCeti
namespace DavisKahan1970

open TauCeti.DavisKahan.ExactSinTheta


open scoped InnerProductSpace

noncomputable section

universe u v

open TauCeti.DavisKahan

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E F G H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

-- Real functional calculus on endomorphisms over an abstract `RCLike` field
-- uses the same local restriction-of-scalars instances as
-- `Geometry/Angle/OperatorAngleGeneric.lean`.  They are deliberately local;
-- `OperatorRealAlgebra.lean` documents why registering them globally changes
-- unrelated scalar-multiplication elaboration.  The normed-algebra instance
-- mirrors the `Proposition35` pattern; the spectrum theorems below need it
-- for `NormedAlgebra ℝ (F →L[𝕜] F)`, which Mathlib does not provide.
local instance realAlgebra : Algebra ℝ (F →L[𝕜] F) :=
  ContinuousLinearMap.realAlgebra (𝕜 := 𝕜) (E := F)

local instance realIsScalarTower : IsScalarTower ℝ 𝕜 (F →L[𝕜] F) :=
  ContinuousLinearMap.realIsScalarTower (𝕜 := 𝕜) (E := F)

local instance realNormedAlgebra : NormedAlgebra ℝ (F →L[𝕜] F) :=
  { realAlgebra with
    norm_smul_le := by
      intro r T
      rw [← IsScalarTower.algebraMap_smul 𝕜]
      simpa using norm_smul_le (algebraMap ℝ 𝕜 r) T }

attribute [local instance] ContinuousLinearMap.instStarOrderedRingRCLike

/-- The trial-coordinate part of the Davis--Kahan Section 2 setup.

`E₀` is an isometric coordinate map for the trial subspace and `R` is exactly
the residual `A E₀ - E₀ A₀` on the domain of the possibly unbounded trial
operator `A₀`. -/
structure IsTrialResidual
    (A : E →ₗ.[𝕜] E)
    (A₀ : F →ₗ.[𝕜] F)
    (E₀ : F →L[𝕜] E)
    (R : F →L[𝕜] E) : Prop where
  isometry : IsometricEmbedding E₀
  mapsDomain : ∀ x : A₀.domain, E₀ (x : F) ∈ A.domain
  residualEquation : ∀ x : A₀.domain,
    A ⟨E₀ (x : F), mapsDomain x⟩ -
      E₀ (A₀ x) = R (x : F)

/-- The trial residual *relation* alone: `E₀` carries `dom A₀` into `dom A`, and
`R` is the residual `A E₀ − E₀ A₀` there.

This is `IsTrialResidual` with the isometry dropped, and it is the half the
Section 6 generalized theorems share with the Section 2 sine theorem.  Section 2
asks for an isometric trial map; Theorems 6.1 and 6.2 ask only for a lower frame
bound `LowerFrameBound E₀ ε`, which an isometry satisfies with `ε = 1` but which
a general trial map satisfies with a smaller constant -- and that constant is the
factor the printed generalized bound carries.  Splitting the predicate is what
lets both surfaces take the same residual hypothesis without either of them
being over- or under-strengthened. -/
structure IsTrialResidualEquation
    (A : E →ₗ.[𝕜] E)
    (A₀ : F →ₗ.[𝕜] F)
    (E₀ : F →L[𝕜] E)
    (R : F →L[𝕜] E) : Prop where
  mapsDomain : ∀ x : A₀.domain, E₀ (x : F) ∈ A.domain
  residualEquation : ∀ x : A₀.domain,
    A ⟨E₀ (x : F), mapsDomain x⟩ -
      E₀ (A₀ x) = R (x : F)

omit [CompleteSpace E] [CompleteSpace F] in
/-- `IsTrialResidual` is exactly the residual relation together with the
isometry.  The Section 2 API is unchanged; this records the decomposition. -/
theorem isTrialResidual_iff_equation_and_isometry
    (A : E →ₗ.[𝕜] E)
    (A₀ : F →ₗ.[𝕜] F)
    (E₀ : F →L[𝕜] E)
    (R : F →L[𝕜] E) :
    IsTrialResidual A A₀ E₀ R ↔
      IsTrialResidualEquation A A₀ E₀ R ∧ IsometricEmbedding E₀ := by
  constructor
  · intro h
    exact ⟨⟨h.mapsDomain, h.residualEquation⟩, h.isometry⟩
  · rintro ⟨he, hiso⟩
    exact ⟨hiso, he.mapsDomain, he.residualEquation⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- The residual relation underlying a Section 2 trial residual. -/
theorem IsTrialResidual.toEquation
    {A : E →ₗ.[𝕜] E} {A₀ : F →ₗ.[𝕜] F} {E₀ R : F →L[𝕜] E}
    (h : IsTrialResidual A A₀ E₀ R) : IsTrialResidualEquation A A₀ E₀ R :=
  ⟨h.mapsDomain, h.residualEquation⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- Fully expanded mathematical meaning of `IsTrialResidual`. -/
theorem isTrialResidual_iff
    (A : E →ₗ.[𝕜] E)
    (A₀ : F →ₗ.[𝕜] F)
    (E₀ : F →L[𝕜] E)
    (R : F →L[𝕜] E) :
    IsTrialResidual A A₀ E₀ R ↔
      IsometricEmbedding E₀ ∧
        ∃ hdom : ∀ x : A₀.domain, E₀ (x : F) ∈ A.domain,
          ∀ x : A₀.domain,
            A ⟨E₀ (x : F), hdom x⟩ -
              E₀ (A₀ x) = R (x : F) := by
  constructor
  · intro h
    exact ⟨h.isometry, h.mapsDomain, h.residualEquation⟩
  · rintro ⟨hE₀, hdom, heq⟩
    exact ⟨hE₀, hdom, heq⟩

/-- The exact spectral-coordinate part of the Section 2 sine theorem.

`F₀` represents the desired exact subspace, while `F₁` represents its
orthogonal complement.  The complementary coordinates intertwine the ambient
operator `A` with the exact complementary block `Λ₁`. -/
structure IsExactSpectralDecomposition
    (A : E →ₗ.[𝕜] E)
    (Λ₁ : G →ₗ.[𝕜] G)
    (F₀ : H →L[𝕜] E)
    (F₁ : G →L[𝕜] E) : Prop where
  desiredIsometry : IsometricEmbedding F₀
  complementIsometry : IsometricEmbedding F₁
  orthogonal : F₀.adjoint ∘L F₁ = 0
  complete :
    F₀ ∘L F₀.adjoint + F₁ ∘L F₁.adjoint =
      ContinuousLinearMap.id 𝕜 E
  mapsDomain : ∀ y : Λ₁.domain, F₁ (y : G) ∈ A.domain
  intertwines : ∀ y : Λ₁.domain,
    A ⟨F₁ (y : G), mapsDomain y⟩ =
      F₁ (Λ₁ y)

/-- Fully expanded mathematical meaning of `IsExactSpectralDecomposition`. -/
theorem isExactSpectralDecomposition_iff
    (A : E →ₗ.[𝕜] E)
    (Λ₁ : G →ₗ.[𝕜] G)
    (F₀ : H →L[𝕜] E)
    (F₁ : G →L[𝕜] E) :
    IsExactSpectralDecomposition A Λ₁ F₀ F₁ ↔
      IsometricEmbedding F₀ ∧
        IsometricEmbedding F₁ ∧
          F₀.adjoint ∘L F₁ = 0 ∧
            F₀ ∘L F₀.adjoint + F₁ ∘L F₁.adjoint =
              ContinuousLinearMap.id 𝕜 E ∧
            ∃ hdom : ∀ y : Λ₁.domain, F₁ (y : G) ∈ A.domain,
              ∀ y : Λ₁.domain,
                A ⟨F₁ (y : G), hdom y⟩ =
                  F₁ (Λ₁ y) := by
  constructor
  · intro h
    exact ⟨h.desiredIsometry, h.complementIsometry, h.orthogonal,
      h.complete, h.mapsDomain, h.intertwines⟩
  · rintro ⟨hF₀, hF₁, horth, hcomplete, hdom, hintertwines⟩
    exact ⟨hF₀, hF₁, horth, hcomplete, hdom, hintertwines⟩

/-- The rectangular complementary-projection block whose modulus is the
positive directed sine on trial coordinates. -/
@[expose] noncomputable def sourceDirectedSineBlock
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E) : F →L[𝕜] E :=
  (ContinuousLinearMap.id 𝕜 E - F₀ ∘L F₀.adjoint) ∘L E₀

/-- The positive sine modulus used to reconstruct the directed angle `Θ₀`.

This is the trial-coordinate analogue of
`DavisKahan.Angle.directedSinAngleOperator`.  It is kept as a separate object
from `sourceDirectedSinThetaOperator`: the latter is literally `sin Θ₀` via
continuous functional calculus. -/
@[expose] noncomputable def sourceDirectedSineModulus
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E) : F →L[𝕜] F :=
  ContinuousLinearMap.modulus (sourceDirectedSineBlock E₀ F₀)

/-- The sine-reconstructed directed angle on trial coordinates.

As in `SineTheta/OperatorAngleBridge.lean`, the angle is reconstructed on the
canonical interval `[0, π/2]` by applying `arcsin` to the positive directed
sine.  `SineTheta/AngleIdentity.lean` proves, for the canonical subspace
coordinates, that this construction is exactly Davis--Kahan's cosine-defined
`Θ₀ = arccos |C₀|`. -/
@[expose] noncomputable def sourceDirectedThetaOperator
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E) : F →L[𝕜] F :=
  cfc Real.arcsin (sourceDirectedSineModulus E₀ F₀)

/-- **The literal positive directed sine on trial coordinates.**

Unlike the rectangular analytic representative, this definition spells out
`sin Θ₀`: apply sine by continuous functional calculus to the reconstructed
angle operator.  The canonical angle-identity theorem identifies that angle
with Davis--Kahan's cosine-defined `Θ₀`. -/
@[expose] noncomputable def sourceDirectedSinThetaOperator
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E) : F →L[𝕜] F :=
  cfc Real.sin (sourceDirectedThetaOperator E₀ F₀)

/-- For isometric trial and exact coordinate maps, the positive directed sine
modulus is a contraction.

The block is `(1 - F₀ F₀*) E₀`; `E₀` is a contraction, and the
complementary projection `1 - F₀ F₀*` is one too because its residual is
Pythagorean.  With `y = F₀* a` the adjoint identity makes `a - F₀ y`
orthogonal to `F₀ y`, so `‖a - F₀ y‖² = ‖a‖² - ‖y‖² ≤ ‖a‖²`.  The estimate
is the operator norm's composition law applied to that factorization.  The
argument is pointwise and uses the adjoint only through the single identity
`⟪x, A* y⟫ = ⟪A x, y⟫`, keeping the term cheap for downstream consumers. -/
theorem norm_sourceDirectedSineModulus_le_one
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E)
    (hE₀ : IsometricEmbedding E₀) (hF₀ : IsometricEmbedding F₀) :
    ‖sourceDirectedSineModulus E₀ F₀‖ ≤ 1 := by
  have hres : ‖ContinuousLinearMap.id 𝕜 E - F₀ ∘L F₀.adjoint‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    set y := F₀.adjoint a
    have hswap : RCLike.re (⟪a, F₀ y⟫_𝕜) = RCLike.re (⟪F₀ y, a⟫_𝕜) := by
      rw [← inner_conj_symm, RCLike.conj_re]
    have hcross : RCLike.re (⟪a, F₀ y⟫_𝕜) = RCLike.re (⟪y, y⟫_𝕜) := by
      rw [hswap, ← (ContinuousLinearMap.adjoint_inner_right F₀ y a)]
    have hsq : ‖a - F₀ y‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      calc
        ‖a - F₀ y‖ ^ 2 = RCLike.re (⟪a - F₀ y, a - F₀ y⟫_𝕜) :=
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜) _
        _ = ‖a‖ ^ 2 - 2 * RCLike.re (⟪a, F₀ y⟫_𝕜) +
              RCLike.re (⟪F₀ y, F₀ y⟫_𝕜) := by
          simp only [inner_sub_right, inner_sub_left, map_sub]
          rw [hswap, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
          ring
        _ = ‖a‖ ^ 2 - 2 * RCLike.re (⟪a, F₀ y⟫_𝕜) + ‖y‖ ^ 2 := by
          rw [inner_self_eq_norm_sq, hF₀ y]
        _ = ‖a‖ ^ 2 - ‖y‖ ^ 2 := by
          rw [hcross, inner_self_eq_norm_sq]
          ring
        _ ≤ ‖a‖ ^ 2 := by
          nlinarith [sq_nonneg ‖y‖]
    simpa [mul_one, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [sourceDirectedSineModulus, ContinuousLinearMap.norm_modulus,
      sourceDirectedSineBlock]
  calc
    ‖(ContinuousLinearMap.id 𝕜 E - F₀ ∘L F₀.adjoint) ∘L E₀‖ ≤
        ‖ContinuousLinearMap.id 𝕜 E - F₀ ∘L F₀.adjoint‖ * ‖E₀‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 :=
      mul_le_mul hres
        (TauCeti.DavisKahan.ExactSinTheta.opNorm_le_one_of_isometry hE₀)
        (norm_nonneg _) zero_le_one
    _ = 1 := by ring

/-- The spectrum of the positive directed sine modulus lies in `[0,1]`. -/
theorem spectrum_sourceDirectedSineModulus_subset_Icc
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E)
    (hE₀ : IsometricEmbedding E₀) (hF₀ : IsometricEmbedding F₀) :
    spectrum ℝ (sourceDirectedSineModulus E₀ F₀) ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg
    (ContinuousLinearMap.modulus_nonneg (sourceDirectedSineBlock E₀ F₀)) hx, ?_⟩
  have habs : ‖x‖ ≤ ‖sourceDirectedSineModulus E₀ F₀‖ := spectrum.norm_le_norm_of_mem hx
  rw [Real.norm_eq_abs] at habs
  exact (le_abs_self x).trans
    (habs.trans (norm_sourceDirectedSineModulus_le_one E₀ F₀ hE₀ hF₀))

/-- Applying sine to the source-directed angle recovers exactly the modulus of
the rectangular complementary-projection block.  This is the bridge used by
the analytic proof of the sine-theta inequality. -/
theorem sourceDirectedSinThetaOperator_eq_modulus
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E)
    (hE₀ : IsometricEmbedding E₀) (hF₀ : IsometricEmbedding F₀) :
    sourceDirectedSinThetaOperator E₀ F₀ =
      ContinuousLinearMap.modulus (sourceDirectedSineBlock E₀ F₀) := by
  have hsa : IsSelfAdjoint (sourceDirectedSineModulus E₀ F₀) :=
    ContinuousLinearMap.isSelfAdjoint_modulus _
  rw [sourceDirectedSinThetaOperator, sourceDirectedThetaOperator,
    ← cfc_comp Real.sin Real.arcsin (sourceDirectedSineModulus E₀ F₀)
      hsa Real.continuous_sin.continuousOn
      Real.continuous_arcsin.continuousOn]
  calc
    cfc (Real.sin ∘ Real.arcsin) (sourceDirectedSineModulus E₀ F₀) =
        cfc (fun x : ℝ => x) (sourceDirectedSineModulus E₀ F₀) := by
      apply cfc_congr
      intro x hx
      have hxi := spectrum_sourceDirectedSineModulus_subset_Icc
        E₀ F₀ hE₀ hF₀ hx
      exact Real.sin_arcsin (by linarith [hxi.1]) hxi.2
    _ = sourceDirectedSineModulus E₀ F₀ := cfc_id' ℝ _
    _ = ContinuousLinearMap.modulus (sourceDirectedSineBlock E₀ F₀) := rfl

end

end DavisKahan1970
end TauCeti
