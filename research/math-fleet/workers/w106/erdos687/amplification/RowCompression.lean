module

public import Mathlib

public section

namespace W106.RowCompression

/-- The colours of a single row that cover every site still uncovered. -/
noncomputable def finishingColours {Site Colour : Type*} [Fintype Colour]
    (uncovered : Finset Site) (row : Site → Colour) : Finset Colour := by
  classical
  exact Finset.univ.filter (fun colour => ∀ t ∈ uncovered, row t = colour)

@[simp] theorem finishingColours_singleton {Site Colour : Type*} [Fintype Colour]
    (t : Site) (row : Site → Colour) :
    finishingColours {t} row = {row t} := by
  classical
  ext c
  simp [finishingColours, eq_comm]

/-- Replacing a row by one injective on the remaining sites minimises the number
of colours that finish their cover. The uncovered sites and the alphabet are arbitrary. -/
theorem finishingColours_card_le {Site Colour : Type*} [Fintype Colour]
    (U : Finset Site) (separated actual : Site → Colour)
    (hinj : Set.InjOn separated (↑U : Set Site)) :
    (finishingColours U separated).card ≤ (finishingColours U actual).card := by
  classical
  rcases U.eq_empty_or_nonempty with hU | ⟨t, ht⟩
  · simp [hU, finishingColours]
  by_cases hsingle : U = {t}
  · simp [hsingle]
  have hempty : finishingColours U separated = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have heq : ∀ s ∈ U, separated s = c := (Finset.mem_filter.mp hc).2
    apply hsingle
    ext s
    constructor
    · intro hs
      exact Finset.mem_singleton.mpr (hinj hs ht ((heq s hs).trans (heq t ht).symm))
    · intro hs
      obtain rfl := Finset.mem_singleton.mp hs
      exact ht
  simp [hempty]

/-- Summing over all assignments of the other rows preserves the comparison.
A state determines exactly the sites those other rows leave uncovered. -/
theorem total_finishingColours_le {Site Colour State : Type*} [Fintype Colour]
    (states : Finset State) (uncovered : State → Finset Site)
    (separated actual : Site → Colour) (hinj : Function.Injective separated) :
    (∑ s ∈ states, (finishingColours (uncovered s) separated).card) ≤
      ∑ s ∈ states, (finishingColours (uncovered s) actual).card := by
  exact Finset.sum_le_sum fun s _ =>
    finishingColours_card_le (uncovered s) separated actual hinj.injOn

#print axioms finishingColours_card_le
#print axioms total_finishingColours_le

end W106.RowCompression
