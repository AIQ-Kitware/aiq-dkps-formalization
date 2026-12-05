module

public import Challenge.DavisKahanSource.NormEstimates.Section6Vocabulary
public import Challenge.DavisKahanSource.HeadlineSine.Leaderboard
public import DavisKahan.Sources.DavisKahan1970.Section456WhereDefinedNorms
public import DavisKahan.Sources.DavisKahan1970.Section6SourceScope

/-! # Davis–Kahan 1970, norm and singular-value estimates in Section 6 -/

public section

noncomputable section

namespace DavisKahanStandalone

open scoped ENNReal InnerProductSpace

universe u v

private def ofSource {𝕜 : Type u} [RCLike 𝕜]
    (N : TauCeti.DavisKahan.ExactSinTheta.NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜) :
    NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜 :=
  ⟨N.toSymmetricOperatorIdealFamily, N.gauge_rankOne_eq_one, N.gauge_le_of_forall_kyFanApproximationGauge_le_defined⟩

section Trial

variable {𝕜 : Type u} [RCLike 𝕜] {E F G H : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {A : E →ₗ.[𝕜] E} {A₀ : F →ₗ.[𝕜] F} {Λ₁ : G →ₗ.[𝕜] G}
  {E₀ R : F →L[𝕜] E} {F₀ : H →L[𝕜] E} {F₁ : G →L[𝕜] E}

omit [CompleteSpace E] [CompleteSpace F] in
private theorem IsTrialResidualEquation.toSource (h : IsTrialResidualEquation A A₀ E₀ R) :
    TauCeti.DavisKahan1970.IsTrialResidualEquation A A₀ E₀ R :=
  ⟨h.mapsDomain, h.residualEquation⟩

private theorem IsExactSpectralDecomposition.toSource
    (h : IsExactSpectralDecomposition A Λ₁ F₀ F₁) :
    TauCeti.DavisKahan1970.IsExactSpectralDecomposition A Λ₁ F₀ F₁ :=
  ⟨h.desired_norm_eq, h.complement_norm_eq, h.orthogonal, h.complete, h.mapsDomain,
    h.intertwines⟩

end Trial

/-- DK-6.1-thm. -/
theorem theorem6_1_whereDefinedUIN_complex
    {E₀' F₀' : Type v}
    [NormedAddCommGroup E₀'] [InnerProductSpace ℂ E₀'] [CompleteSpace E₀']
    [NormedAddCommGroup F₀'] [InnerProductSpace ℂ F₀'] [CompleteSpace F₀']
    {E F G H : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (A : E →ₗ.[ℂ] E) (A₀ : F →ₗ.[ℂ] F) (Λ₁ : G →ₗ.[ℂ] G)
    (E₀ : F →L[ℂ] E) (F₀ : H →L[ℂ] E) (F₁ : G →L[ℂ] E) (R : F →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidualEquation A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {ε : ℝ} (hε : 0 < ε) (hframe : ∀ x, ε * ‖x‖ ≤ ‖E₀ x‖)
    {δ : ℝ} (hδ : 0 < δ) (hgap : FormBoundedSylvesterGap A₀ Λ₁ δ)
    (S : E₀' →L[ℂ] F₀')
    (hs : S.SameSingularValues
      ((ContinuousLinearMap.id ℂ E - F₀ ∘L F₀.adjoint) ∘L E₀.polarFactor)) :
    N.Mem S → N.Mem R →
      δ * ε * N.gaugeReal S ≤ N.gaugeReal R := by
  have hframe' : TauCeti.DavisKahan.ExactSinTheta.LowerFrameBound E₀ ε := hframe
  have hs' : S.SameSingularValues
      (TauCeti.DavisKahan.ExactSinTheta.directedSinThetaOperator E₀ F₀ hframe' hε) := by
    rwa [TauCeti.DavisKahan.ExactSinTheta.directedSinThetaOperator_eq_polarFactor]
  exact TauCeti.DavisKahan1970.theorem6_1_whereDefinedUIN_complex
    N.toSource A A₀ Λ₁ E₀ F₀ F₁ R hA hA₀ hΛ₁ htrial.toSource hexact.toSource hε hframe' hδ
    hgap.toSource ⟨S, hs'⟩

/-- DK-6.1-thm. -/
theorem theorem6_1_whereDefinedUIN_real
    {E₀' F₀' : Type v}
    [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [CompleteSpace E₀']
    [NormedAddCommGroup F₀'] [InnerProductSpace ℝ F₀'] [CompleteSpace F₀']
    {E F G H : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (A : E →ₗ.[ℝ] E) (A₀ : F →ₗ.[ℝ] F) (Λ₁ : G →ₗ.[ℝ] G)
    (E₀ : F →L[ℝ] E) (F₀ : H →L[ℝ] E) (F₁ : G →L[ℝ] E) (R : F →L[ℝ] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidualEquation A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {ε : ℝ} (hε : 0 < ε) (hframe : ∀ x, ε * ‖x‖ ≤ ‖E₀ x‖)
    {δ : ℝ} (hδ : 0 < δ) (hgap : FormBoundedSylvesterGap A₀ Λ₁ δ)
    (S : E₀' →L[ℝ] F₀')
    (hs : S.SameSingularValues
      ((ContinuousLinearMap.id ℝ E - F₀ ∘L F₀.adjoint) ∘L E₀.polarFactor)) :
    N.Mem S → N.Mem R →
      δ * ε * N.gaugeReal S ≤ N.gaugeReal R := by
  have hframe' : TauCeti.DavisKahan.ExactSinTheta.LowerFrameBound E₀ ε := hframe
  have hs' : S.SameSingularValues
      (TauCeti.DavisKahan.ExactSinTheta.directedSinThetaOperatorReal E₀ F₀ hframe' hε) := by
    rwa [TauCeti.DavisKahan.ExactSinTheta.directedSinThetaOperatorReal_eq_polarFactor]
  exact TauCeti.DavisKahan1970.theorem6_1_whereDefinedUIN_real
    N.toSource A A₀ Λ₁ E₀ F₀ F₁ R hA hA₀ hΛ₁ htrial.toSource hexact.toSource hε hframe' hδ
    hgap.toSource ⟨S, hs'⟩

/-- DK-6.2-lem. -/
theorem lemma6_2_whereDefinedUIN_rclike {𝕜 : Type} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} 𝕜)
    (U V : Submodule 𝕜 E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    {K : E →L[𝕜] E} :
    N.Mem (diagonalPair U V K) → N.Mem K →
      N.gaugeReal (diagonalPair U V K) ≤ N.gaugeReal K := by
  exact TauCeti.DavisKahan1970.lemma6_2_whereDefinedUIN_rclike N.toSource U V

/-- DK-6.1-prop. -/
theorem proposition6_1_commonDomain_whereDefinedUIN_rclike
    {𝕜 : Type u} [RCLike 𝕜]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{u, v} 𝕜)
    {A B : E →ₗ.[𝕜] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    {U V : Submodule 𝕜 E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (hU : _root_.LinearPMap.IsReducing A U)
    (hV : _root_.LinearPMap.IsReducing B V)
    (Hop : E →L[𝕜] E) (hdomain : A.domain = B.domain)
    (hperturbation : ∀ (x : E) (hxA : x ∈ A.domain) (hxB : x ∈ B.domain),
      B ⟨x, hxB⟩ - A ⟨x, hxA⟩ = Hop x)
    {δ : ℝ} (hδ : 0 < δ)
    (hgapUV : FormBoundedSylvesterGap
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hU.isInvariant))
      (B.restrict (_root_.LinearPMap.isInvariant_iff.mp hV.orthogonal.isInvariant)) δ)
    (hgapVU : FormBoundedSylvesterGap
      (B.restrict (_root_.LinearPMap.isInvariant_iff.mp hV.isInvariant))
      (A.restrict (_root_.LinearPMap.isInvariant_iff.mp hU.orthogonal.isInvariant)) δ) :
    N.Mem (ambientSine U V) → N.Mem Hop →
      δ * N.gaugeReal (ambientSine U V) ≤ N.gaugeReal Hop := by
  have h := TauCeti.DavisKahan1970.proposition6_1_commonDomain_whereDefinedUIN_rclike
    N.toSource hA hB hU hV Hop hdomain hperturbation hδ hgapUV.toSource hgapVU.toSource
  rwa [TauCeti.DavisKahan.Angle.ambientSinThetaOperator_eq_sinAngleOperator] at h

/-- DK-6.1-lem. -/
theorem lemma6_1_sourceOperators_whereDefinedUIN_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (Ω Γ : Submodule ℂ E) [Ω.HasOrthogonalProjection] [Γ.HasOrthogonalProjection]
    (K L : E →L[ℂ] E)
    (h₀ : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ,
      M.Mem (projectionBlock Ω Γ K) →
        M.Mem (projectionBlock Ω Γ L) →
        M.gaugeReal (projectionBlock Ω Γ K) ≤ M.gaugeReal (projectionBlock Ω Γ L))
    (h₁ : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ,
      M.Mem (projectionBlock Ωᗮ Γᗮ K) →
        M.Mem (projectionBlock Ωᗮ Γᗮ L) →
        M.gaugeReal (projectionBlock Ωᗮ Γᗮ K) ≤ M.gaugeReal (projectionBlock Ωᗮ Γᗮ L)) :
    N.Mem (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) →
      N.Mem (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) →
      N.gaugeReal (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) ≤
        N.gaugeReal (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) := by
  exact TauCeti.DavisKahan1970.lemma6_1_sourceOperators_whereDefinedUIN_complex
    N.toSource Ω Γ K L (fun M => h₀ (ofSource M)) (fun M => h₁ (ofSource M))

/-- DK-6.1-lem. -/
theorem lemma6_1_converse_sourceOperators_whereDefinedUIN_complex
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ)
    (Ω Γ : Submodule ℂ E) [Ω.HasOrthogonalProjection] [Γ.HasOrthogonalProjection]
    (K L : E →L[ℂ] E)
    (hK : ContinuousLinearMap.SameSingularValues (projectionBlock Ω Γ K) (projectionBlock Ωᗮ Γᗮ K))
    (hL : ContinuousLinearMap.SameSingularValues (projectionBlock Ω Γ L) (projectionBlock Ωᗮ Γᗮ L))
    (hsum : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℂ,
      M.Mem (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) →
        M.Mem (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) →
        M.gaugeReal (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) ≤
        M.gaugeReal (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L)) :
    N.Mem (projectionBlock Ω Γ K) →
      N.Mem (projectionBlock Ω Γ L) →
      N.gaugeReal (projectionBlock Ω Γ K) ≤ N.gaugeReal (projectionBlock Ω Γ L) := by
  exact TauCeti.DavisKahan1970.lemma6_1_converse_sourceOperators_whereDefinedUIN_complex
    N.toSource Ω Γ K L hK hL (fun M => hsum (ofSource M))

/-- DK-6.1-lem. -/
theorem lemma6_1_sourceOperators_whereDefinedUIN_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (Ω Γ : Submodule ℝ E) [Ω.HasOrthogonalProjection] [Γ.HasOrthogonalProjection]
    (K L : E →L[ℝ] E)
    (h₀ : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ,
      M.Mem (projectionBlock Ω Γ K) →
        M.Mem (projectionBlock Ω Γ L) →
        M.gaugeReal (projectionBlock Ω Γ K) ≤ M.gaugeReal (projectionBlock Ω Γ L))
    (h₁ : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ,
      M.Mem (projectionBlock Ωᗮ Γᗮ K) →
        M.Mem (projectionBlock Ωᗮ Γᗮ L) →
        M.gaugeReal (projectionBlock Ωᗮ Γᗮ K) ≤ M.gaugeReal (projectionBlock Ωᗮ Γᗮ L)) :
    N.Mem (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) →
      N.Mem (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) →
      N.gaugeReal (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) ≤
        N.gaugeReal (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) := by
  exact TauCeti.DavisKahan1970.lemma6_1_sourceOperators_whereDefinedUIN_real
    N.toSource Ω Γ K L (fun M => h₀ (ofSource M)) (fun M => h₁ (ofSource M))

/-- DK-6.1-lem. -/
theorem lemma6_1_converse_sourceOperators_whereDefinedUIN_real
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    (N : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ)
    (Ω Γ : Submodule ℝ E) [Ω.HasOrthogonalProjection] [Γ.HasOrthogonalProjection]
    (K L : E →L[ℝ] E)
    (hK : ContinuousLinearMap.SameSingularValues (projectionBlock Ω Γ K) (projectionBlock Ωᗮ Γᗮ K))
    (hL : ContinuousLinearMap.SameSingularValues (projectionBlock Ω Γ L) (projectionBlock Ωᗮ Γᗮ L))
    (hsum : ∀ M : NormalizedSymmetricOperatorIdealFamily.{0, v} ℝ,
      M.Mem (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) →
        M.Mem (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L) →
        M.gaugeReal (projectionBlock Ω Γ K + projectionBlock Ωᗮ Γᗮ K) ≤
        M.gaugeReal (projectionBlock Ω Γ L + projectionBlock Ωᗮ Γᗮ L)) :
    N.Mem (projectionBlock Ω Γ K) →
      N.Mem (projectionBlock Ω Γ L) →
      N.gaugeReal (projectionBlock Ω Γ K) ≤ N.gaugeReal (projectionBlock Ω Γ L) := by
  exact TauCeti.DavisKahan1970.lemma6_1_converse_sourceOperators_whereDefinedUIN_real
    N.toSource Ω Γ K L hK hL (fun M => hsum (ofSource M))

/-- DK-6.2-thm. -/
theorem theorem6_2_vacuity_sourceExact_complex
    {E₀' F₀' E F G H : Type v}
    [NormedAddCommGroup E₀'] [InnerProductSpace ℂ E₀'] [CompleteSpace E₀']
    [NormedAddCommGroup F₀'] [InnerProductSpace ℂ F₀'] [CompleteSpace F₀']
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : E →ₗ.[ℂ] E) (A₀ : F →ₗ.[ℂ] F) (Λ₁ : G →ₗ.[ℂ] G)
    (E₀ : F →L[ℂ] E) (F₀ : H →L[ℂ] E) (F₁ : G →L[ℂ] E) (R : F →L[ℂ] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidualEquation A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {ε : ℝ} (hε : 0 < ε) (hframe : ∀ x, ε * ‖x‖ ≤ ‖E₀ x‖)
    {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ z ∈ A₀.spectrum, ∀ w ∈ Λ₁.spectrum, δ ≤ ‖z - w‖)
    (S : E₀' →L[ℂ] F₀')
    (hs : S.SameSingularValues (E₀.polarFactor.adjoint ∘L F₁)) :
    ENNReal.ofReal (δ * ε) * ((TauCeti.OperatorIdealFamily.hilbertSchmidt _).gauge S) ≤
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt _).gauge R) := by
  have hframe' : TauCeti.DavisKahan.ExactSinTheta.LowerFrameBound E₀ ε := hframe
  have hs' : S.SameSingularValues
      (TauCeti.DavisKahan1970.sectionSixSinThetaBlock E₀ F₁ hframe' hε) := by
    rwa [TauCeti.DavisKahan1970.sectionSixSinThetaBlock_eq_polarFactor]
  exact TauCeti.DavisKahan1970.theorem6_2_vacuity_sourceExact_complex
    A A₀ Λ₁ E₀ F₀ F₁ R hA hA₀ hΛ₁ htrial.toSource hexact.toSource
    hε hframe' hδ hdist ⟨S, hs'⟩

/-- DK-6.2-thm. -/
theorem theorem6_2_vacuity_sourceExact_real
    {E₀' F₀' E F G H : Type v}
    [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [CompleteSpace E₀']
    [NormedAddCommGroup F₀'] [InnerProductSpace ℝ F₀'] [CompleteSpace F₀']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : E →ₗ.[ℝ] E) (A₀ : F →ₗ.[ℝ] F) (Λ₁ : G →ₗ.[ℝ] G)
    (E₀ : F →L[ℝ] E) (F₀ : H →L[ℝ] E) (F₁ : G →L[ℝ] E) (R : F →L[ℝ] E)
    (hA : IsSelfAdjoint A) (hA₀ : IsSelfAdjoint A₀) (hΛ₁ : IsSelfAdjoint Λ₁)
    (htrial : IsTrialResidualEquation A A₀ E₀ R)
    (hexact : IsExactSpectralDecomposition A Λ₁ F₀ F₁)
    {ε : ℝ} (hε : 0 < ε) (hframe : ∀ x, ε * ‖x‖ ≤ ‖E₀ x‖)
    {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ lam ∈ _root_.LinearPMap.realSpectrum A₀,
      ∀ α ∈ _root_.LinearPMap.realSpectrum Λ₁, δ ≤ |lam - α|)
    (S : E₀' →L[ℝ] F₀')
    (hs : S.SameSingularValues (E₀.polarFactor.adjoint ∘L F₁)) :
    ENNReal.ofReal (δ * ε) * ((TauCeti.OperatorIdealFamily.hilbertSchmidt _).gauge S) ≤
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt _).gauge R) := by
  have hframe' : TauCeti.DavisKahan.ExactSinTheta.LowerFrameBound E₀ ε := hframe
  have hs' : S.SameSingularValues
      (TauCeti.DavisKahan1970.sectionSixSinThetaBlockReal E₀ F₁ hframe' hε) := by
    rwa [TauCeti.DavisKahan1970.sectionSixSinThetaBlockReal_eq_polarFactor]
  exact TauCeti.DavisKahan1970.theorem6_2_vacuity_sourceExact_real
    A A₀ Λ₁ E₀ F₀ F₁ R hA hA₀ hΛ₁ htrial.toSource hexact.toSource
    hε hframe' hδ hdist ⟨S, hs'⟩

/-- DK-6.3-lem. -/
theorem lemma6_3_leakage_separable_complex {E' F' : Type v}
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
    [TopologicalSpace.SeparableSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    [TopologicalSpace.SeparableSpace F']
    (K : E' →L[ℂ] F')
    (P : Submodule ℂ E') [P.HasOrthogonalProjection]
    (Q : Submodule ℂ F') [Q.HasOrthogonalProjection]
    (n : ℕ) (hn : 0 < n) (η : ℝ) (hη : 0 < η)
    (hKP : K ∘L P.starProjection = Q.starProjection ∘L K ∘L P.starProjection)
    (hrankP : P.starProjection.rank ≤ (n : Cardinal))
    (hrankQ : Q.starProjection.rank ≤ (n : Cardinal))
    (hnear : approximationEnergy (K ∘L P.starProjection) n >
      approximationEnergy K n - η ^ 2) :
    ‖Q.starProjection ∘L K ∘L (1 - P.starProjection)‖ < η := by
  exact TauCeti.DavisKahan1970.lemma6_3_leakage_separable_complex K P Q n hn η hη hKP hrankP hrankQ hnear

/-- DK-6.3-lem. -/
theorem lemma6_3_leakage_separable_real {E' F' : Type v}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E']
    [TopologicalSpace.SeparableSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
    [TopologicalSpace.SeparableSpace F']
    (K : E' →L[ℝ] F')
    (P : Submodule ℝ E') [P.HasOrthogonalProjection]
    (Q : Submodule ℝ F') [Q.HasOrthogonalProjection]
    (n : ℕ) (hn : 0 < n) (η : ℝ) (hη : 0 < η)
    (hKP : K ∘L P.starProjection = Q.starProjection ∘L K ∘L P.starProjection)
    (hrankP : P.starProjection.rank ≤ (n : Cardinal))
    (hrankQ : Q.starProjection.rank ≤ (n : Cardinal))
    (hnear : approximationEnergy (K ∘L P.starProjection) n >
      approximationEnergy K n - η ^ 2) :
    ‖Q.starProjection ∘L K ∘L (1 - P.starProjection)‖ < η := by
  exact TauCeti.DavisKahan1970.lemma6_3_leakage_separable_real K P Q n hn η hη hKP hrankP hrankQ hnear

end DavisKahanStandalone
