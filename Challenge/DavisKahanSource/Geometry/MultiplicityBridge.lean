module

public import Challenge.DavisKahanSource.Geometry.MultiplicityVocabulary
public import ForTauCeti.Analysis.InnerProductSpace.BorelCalculus.SpectralMultiplicityEquiv

/-! # Equivalence of the pointwise and multiplication-operator spectral models -/

public section

namespace DavisKahanStandalone

open MeasureTheory

private def SpectralMultiplicityData.toSource (𝕜 : Type*) [RCLike 𝕜]
    (D : SpectralMultiplicityData) : TauCeti.MultiplicityDatum 𝕜 :=
  ⟨D.base, D.bound, D.level, D.base_finite, D.bound_nonneg, D.base_supported,
    D.base_supported_level_zero, D.measurableSet_level, D.antitone_level⟩

private def SpectralMultiplicityData.ofSource {𝕜 : Type*} [RCLike 𝕜]
    (D : TauCeti.MultiplicityDatum 𝕜) : SpectralMultiplicityData :=
  ⟨D.base, D.bound, D.level, D.base_finite, D.bound_nonneg, D.base_supported,
    D.base_supported_level_zero, D.measurableSet_level, D.antitone_level⟩

private theorem modelMeasure_eq {𝕜 : Type*} [RCLike 𝕜]
    (D : TauCeti.MultiplicityDatum 𝕜) : (SpectralMultiplicityData.ofSource D).measure = D.measure := by
  ext s hs
  rw [TauCeti.MultiplicityDatum.measure_def, TauCeti.sliceSum_apply _ hs,
    SpectralMultiplicityData.measure, Measure.sum_apply _ hs]
  refine tsum_congr fun k => ?_
  exact Measure.map_apply (measurable_id.prodMk measurable_const) hs

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem operator_apply_ae (D : TauCeti.MultiplicityDatum 𝕜) (x : Lp 𝕜 2 D.measure) :
    (D.operator x : ℂ × ℕ → 𝕜) =ᵐ[D.measure] fun p => RCLike.map ℂ 𝕜 p.1 * x p := by
  filter_upwards [D.coeFn_operator x, D.ae_norm_le_bound] with p h hp
  rw [h, TauCeti.coordTruncField_eq_of_norm_le 𝕜 hp]

private theorem hasMultiplicityModel_iff_source (A : E →L[𝕜] E)
    (D : TauCeti.MultiplicityDatum 𝕜) :
    HasMultiplicityModel A (SpectralMultiplicityData.ofSource D) ↔
      TauCeti.OperatorUnitaryEquiv A D.operator := by
  unfold HasMultiplicityModel
  rw [modelMeasure_eq]
  constructor
  · rintro ⟨e, he⟩
    exact TauCeti.operatorUnitaryEquiv_of_intertwines e fun x =>
      Lp.ext ((he x).trans (operator_apply_ae D (e x)).symm)
  · intro h
    obtain ⟨e, he⟩ := h.exists_intertwiner
    exact ⟨e, fun x => he x ▸ operator_apply_ae D (e x)⟩

theorem sameSpectralMultiplicity_iff_source (A : E →L[𝕜] E) (B : F →L[𝕜] F) :
    SameSpectralMultiplicity A B ↔ TauCeti.SameSpectralMultiplicity A B := by
  constructor
  · rintro ⟨D, D', hA, hB, hμ, hμ', hlevels⟩
    exact TauCeti.sameSpectralMultiplicity_of_models (D.toSource 𝕜) (D'.toSource 𝕜)
      ((hasMultiplicityModel_iff_source A _).mp hA)
      ((hasMultiplicityModel_iff_source B _).mp hB) ⟨hμ, hμ'⟩ hlevels
  · intro h
    obtain ⟨D, D', hA, hB, ⟨hμ, hμ'⟩, hlevels⟩ := h.exists_models
    exact ⟨SpectralMultiplicityData.ofSource D, SpectralMultiplicityData.ofSource D',
      (hasMultiplicityModel_iff_source A _).mpr hA,
      (hasMultiplicityModel_iff_source B _).mpr hB, hμ, hμ', hlevels⟩

end DavisKahanStandalone
