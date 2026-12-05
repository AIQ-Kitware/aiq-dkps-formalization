module

public import Challenge.DavisKahanSource.HeadlineSine.Vocabulary
public import DavisKahan.Sources.DavisKahan1970.SineTheta.Presentation

/-! # Solution from the existing unbounded Davis–Kahan theorem -/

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

/-- The production ideal has the same gauge, normalization, and Ky Fan comparison. -/
@[expose] def NormalizedSymmetricOperatorIdealFamily.toSource
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜) :
    TauCeti.DavisKahan.ExactSinTheta.NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜 :=
  ⟨N.ideal, N.rankOneNormalization, N.kyFanDominanceWhereDefined⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- Translate the explicit form bounds into the production gap constructors. -/
theorem FormBoundedSylvesterGap.toSource {A : E →ₗ.[𝕜] E} {B : F →ₗ.[𝕜] F}
    {δ : ℝ} (hgap : FormBoundedSylvesterGap A B δ) :
    TauCeti.DavisKahan.Sylvester.FormBoundedSylvesterGap A B δ := by
  cases hgap with
  | intervalExterior hβα hsep =>
    exact .intervalExterior hβα hsep
  | leftAboveRightBelow c hleft hright =>
    exact .leftAboveRightBelow c
      ((TauCeti.LinearPMap.semiboundedBelow_iff A (c + δ)).2 hleft)
      ((TauCeti.LinearPMap.semiboundedAbove_iff B c).2 hright)
  | leftBelowRightAbove c hleft hright =>
    exact .leftBelowRightAbove c
      ((TauCeti.LinearPMap.semiboundedAbove_iff A c).2 hleft)
      ((TauCeti.LinearPMap.semiboundedBelow_iff B (c + δ)).2 hright)

/-- S2-sin-theta. The sine-theta estimate whenever both displayed norms exist. -/
theorem sinTheta
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜)
    (A : E →ₗ.[𝕜] E) (A₀ : F →ₗ.[𝕜] F) (Λ₁ : G →ₗ.[𝕜] G)
    (E₀ : F →L[𝕜] E) (F₀ : H →L[𝕜] E) (F₁ : G →L[𝕜] E) (R : F →L[𝕜] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidual A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : FormBoundedSylvesterGap A₀ Λ₁ δ) :
    N.Mem (directedSine E₀ F₀) → N.Mem R →
      δ * N.gaugeReal (directedSine E₀ F₀) ≤ N.gaugeReal R := by
  have htrial' : TauCeti.DavisKahan1970.IsTrialResidual A A₀ E₀ R :=
    ⟨htrial.norm_eq, htrial.mapsDomain, htrial.residualEquation⟩
  have hexact' : TauCeti.DavisKahan1970.IsExactSpectralDecomposition A Λ₁ F₀ F₁ :=
    ⟨hexact.desired_norm_eq, hexact.complement_norm_eq, hexact.orthogonal, hexact.complete,
      hexact.mapsDomain, hexact.intertwines⟩
  have hsine : TauCeti.DavisKahan1970.sourceDirectedSinThetaOperator E₀ F₀ =
      directedSine E₀ F₀ :=
    TauCeti.DavisKahan1970.sourceDirectedSinThetaOperator_eq_modulus E₀ F₀
      htrial'.isometry hexact'.desiredIsometry
  have h := TauCeti.DavisKahan1970.sinTheta_unbounded_formGap_whereDefinedUIN_rclike
    N.toSource A A₀ Λ₁ E₀ F₀ F₁ R hA hA₀ hΛ₁ htrial' hexact' hδ hgap.toSource
  rw [hsine] at h
  exact h

end DavisKahanStandalone

#print axioms DavisKahanStandalone.sinTheta
