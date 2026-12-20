import E19CensusInduction

namespace E19PrunedTail
open E19AutomaticExtension E19LayerWitness E19CensusAdvance E19CensusInduction
open E19CensusInvariants E19Unordered

/-- The original extension machinery transports a physical line to a candidate of
the current representative. Its child may be used directly as the next
representative, without computing a row-canonical normal form. -/
theorem visit {old p : List Nat} {m : Nat} (iso : Equivalent 12 old p)
    (nd : old.Nodup) (legal : Legal (m :: old)) (regularity : regular p = true) :
    ∃ x ∈ candidates p, Equivalent 12 (m :: old) (x :: p) := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne] at regularity
  obtain ⟨⟨⟨modelND,widthLimit⟩,small⟩,packed⟩ := regularity
  cases legal with
  | extend previous bound linear lower upper budget =>
    obtain ⟨sameMin,sameLoss⟩ := numerical_budgets (size_multiset iso nd modelND previous.bounds)
    exact E19TransportExtension.step (width := width p) (minimum := minimum p) (cost := loss p)
      iso bound small packed widthLimit linear (sameMin ▸ lower) upper (sameLoss ▸ budget)

end E19PrunedTail
