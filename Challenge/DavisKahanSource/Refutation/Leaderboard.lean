module

public import DavisKahan.Sources.DavisKahan1970.Section4
public import Challenge.DavisKahanSource.Refutation.Vocabulary

/-! Production proofs of the Davis–Kahan 1970 source statements. -/

public section

namespace DavisKahanStandalone

theorem proposition4_4_refuted : ¬ DavisKahanProposition4_4_Finite.{0} := by
  intro hprop
  apply TauCeti.DavisKahan1970.proposition4_4_refuted
  intro E _ _ _ U V _ _ hacute hshort W hmap N
  rw [TauCeti.DavisKahan.FiniteDimensional.directRotation_toLinearMap U V hacute]
  exact hprop E U V hacute hshort W hmap N

end DavisKahanStandalone

#print axioms DavisKahanStandalone.proposition4_4_refuted
