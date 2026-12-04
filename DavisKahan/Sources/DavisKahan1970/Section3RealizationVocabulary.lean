/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, OpenAI GPT-5.6 Thinking, Claude Opus 5
-/

module

public import ForTauCeti.Analysis.InnerProductSpace.RealContinuousFunctionalCalculus
public import ForTauCeti.Analysis.RCLike.ScalarTransportFunctionalCalculus
public import ForTauCeti.Analysis.InnerProductSpace.BorelCalculus.SpectralMultiplicityEquiv

/-! The spectral multiplicity and ambient dimension data in Theorem 3.1. -/

public section

namespace TauCeti.DavisKahan1970

open scoped InnerProductSpace

attribute [local instance] ContinuousLinearMap.realAlgebra
  ContinuousLinearMap.realIsScalarTower ContinuousLinearMap.instStarOrderedRingRCLike

universe u v w

section

variable {𝕜' : Type*} [RCLike 𝕜']
variable {G₀ : Type u} [NormedAddCommGroup G₀] [InnerProductSpace 𝕜' G₀] [CompleteSpace G₀]
variable {G₁ : Type v} [NormedAddCommGroup G₁] [InnerProductSpace 𝕜' G₁] [CompleteSpace G₁]
variable {Θ₀ : G₀ →L[𝕜'] G₀} {Θ₁ : G₁ →L[𝕜'] G₁}

/-- The nonzero part of an angle operator: the orthogonal complement of the kernel of its sine,
which is `closure (Ran Θ)` on the printed spectrum. -/
noncomputable abbrev nonzeroPart (Θ : G₀ →L[𝕜'] G₀) : Submodule 𝕜' G₀ :=
  (LinearMap.ker ((cfc Real.sin Θ : G₀ →L[𝕜'] G₀) : G₀ →ₗ[𝕜'] G₀))ᗮ

/-- The nonzero part is invariant: `sin Θ` commutes with `Θ`, so its kernel is `Θ`-invariant,
and self-adjointness carries that to the orthogonal complement. -/
theorem invariantFor_nonzeroPart (hΘ : IsSelfAdjoint Θ₀) :
    ∀ x ∈ nonzeroPart Θ₀, Θ₀ x ∈ nonzeroPart Θ₀ := by
  intro x hx
  have hcomm : Commute (cfc Real.sin Θ₀) Θ₀ := (Commute.refl Θ₀).cfc_real Real.sin
  refine (Submodule.mem_orthogonal _ _).2 fun y hy => ?_
  have hky : cfc Real.sin Θ₀ y = 0 := by simpa using (LinearMap.mem_ker).1 hy
  have hy' : cfc Real.sin Θ₀ (Θ₀ y) = 0 := by
    have h := congrArg (fun T : G₀ →L[𝕜'] G₀ => T y) hcomm.eq
    simp only [mul_apply_eq_comp] at h
    rw [h, hky, map_zero]
  have hmem : Θ₀ y ∈ LinearMap.ker ((cfc Real.sin Θ₀ : G₀ →L[𝕜'] G₀) : G₀ →ₗ[𝕜'] G₀) := by
    simpa using hy'
  have hself : ContinuousLinearMap.adjoint Θ₀ = Θ₀ :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp hΘ
  have hthis := (Submodule.mem_orthogonal _ _).1 hx (Θ₀ y) hmem
  rw [← ContinuousLinearMap.adjoint_inner_left, hself]
  exact hthis

/-- **The printed multiplicity hypothesis**: the two angle operators have the same spectral
multiplicity data on their nonzero parts, with the null spaces unconstrained. -/
@[expose] def SameSpectralMultiplicityAwayFromZero
    (hΘ₀ : IsSelfAdjoint Θ₀) (hΘ₁ : IsSelfAdjoint Θ₁) : Prop :=
  TauCeti.SameSpectralMultiplicity
    (Θ₀.restrict (invariantFor_nonzeroPart hΘ₀))
    (Θ₁.restrict (invariantFor_nonzeroPart hΘ₁))

end

/-- **The source's ambient dimension clause**, `dim A₀ + dim A₁ = dim H`, as a
proposition about the three spaces.

For Hilbert spaces, equality of Hilbert dimensions is equivalent to the existence
of a linear isometric equivalence, and this is the form the realization consumes. -/
@[expose]
def SameHilbertDimensionSum (𝕜 : Type*) [RCLike 𝕜]
    (A₀ : Type u) [NormedAddCommGroup A₀] [InnerProductSpace 𝕜 A₀]
    (A₁ : Type v) [NormedAddCommGroup A₁] [InnerProductSpace 𝕜 A₁]
    (H : Type w) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : Prop :=
  Nonempty (WithLp 2 (A₀ × A₁) ≃ₗᵢ[𝕜] H)

end TauCeti.DavisKahan1970
