import FirstPrincipalDegreeLoss
import FiniteSeparatorPruning

/-! Schmidt rank obstructs a rayless counterexample at a missing principal order type. -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

theorem principal_loss_bounds_separator_rank {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal) (size : typeLT V = ω ^ η)
    (absent : ω ^ η ∉ independentSpectrum G) {κ : Cardinal} (reg : κ.IsRegular)
    (below : κ ≤ (ω ^ η).card) :
    ∃ b < (Order.succ #V).ord, Order.IsSuccLimit b ∧
      typeLT (transfiniteDegreeLayer κ G b) < ω ^ η ∧
      (∀ i < b, typeLT (transfiniteDegreeLayer κ G i) = ω ^ η) ∧
      ∀ a, DegreePruning.SeparatorCertificate G.neighborSet Set.univ a → b ≤ a := by
  obtain ⟨b,cutoff,lim,loss,earlier⟩ :=
    first_principal_degree_loss_is_limit G rayless η size absent reg below
  refine ⟨b,cutoff,lim,loss,earlier,?_⟩
  intro a cert
  apply DegreePruning.limit_le_separator_rank reg.aleph0_le G.neighborSet cert lim
  intro i hi
  apply Set.nonempty_iff_ne_empty.mpr
  intro empty
  have live := earlier i hi
  change typeLT (DegreePruning.layer κ G.neighborSet Set.univ i) = ω ^ η at live
  rw [empty] at live
  have eq : (0 : Ordinal) = ω ^ η := by simpa using live
  exact (ne_of_lt (Ordinal.opow_pos η Ordinal.omega0_pos)) eq

/-- A finite Schmidt-rank witness forces an independent copy of the entire
principal order type; the statement uses the actual independent spectrum. -/
theorem finite_separator_principal_copy {V : Type} [LinearOrder V] [WellFoundedLT V]
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (η : Ordinal) (size : typeLT V = ω ^ η)
    {κ : Cardinal} (reg : κ.IsRegular) (below : κ ≤ (ω ^ η).card)
    {a : Ordinal} (small : a < ω)
    (cert : DegreePruning.SeparatorCertificate G.neighborSet Set.univ a) :
    ω ^ η ∈ independentSpectrum G := by
  by_contra missing
  obtain ⟨b,_,lim,_,_,bound⟩ :=
    principal_loss_bounds_separator_rank G rayless η size missing reg below
  exact small.not_ge ((Ordinal.omega0_le_of_isSuccLimit lim).trans (bound a cert))

end OrdinalRay

#print axioms OrdinalRay.principal_loss_bounds_separator_rank
#print axioms OrdinalRay.finite_separator_principal_copy
