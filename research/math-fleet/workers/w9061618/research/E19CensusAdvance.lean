import E19CensusInvariants

namespace E19CensusAdvance
open E19MaskKey E19Select E19Unordered E19AutomaticExtension E19CensusInvariants E19LayerWitness

/-- The executable invariants of a census representative include the actual
support width and exactly one copy of each row. -/
def regular (model : List Nat) : Bool :=
  decide model.Nodup && decide (width model ≤ 12) &&
  model.all (fun m => decide (m < 2^(width model))) &&
  (List.range (width model)).all (fun x => key x model != 0)

/-- A certified finite layer covers every extension of an isomorphic original
family. The minimum line size and loss budget are calculated on the original
family and are transported to its representative by the size-multiset theorem. -/
theorem advance {original model : List Nat} {mask : Nat} {layer : List (List Nat)}
    {edges : List Edge} (previous : Equivalent 12 original model)
    (originalND : original.Nodup) (bounded : ∀ m ∈ original, m < 2^12)
    (representative : regular model = true) (pass : checked model layer edges = true)
    (newBound : mask < 2^12)
    (linear : ∀ m ∈ original, ∀ x y, mask.testBit x = true → mask.testBit y = true →
      m.testBit x = true → m.testBit y = true → x = y)
    (minSize : minimum original ≤ (points mask).length) (maxSize : (points mask).length < 6)
    (budget : loss original + ((points mask).length * ((points mask).length - 1) / 2 - 1) ≤ 23) :
    ∃ rows ∈ layer, Equivalent 12 (mask :: original) rows := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne] at representative
  obtain ⟨⟨⟨modelND,widthLimit⟩,small⟩,packed⟩ := representative
  obtain ⟨sameMin,sameLoss⟩ := numerical_budgets (size_multiset previous originalND modelND bounded)
  obtain ⟨m,hm,iso⟩ := E19TransportExtension.step (width := width model)
    (minimum := minimum model) (cost := loss model) previous newBound small packed widthLimit linear
    (sameMin ▸ minSize) maxSize (sameLoss ▸ budget)
  obtain ⟨rows,member,normalize⟩ := covers pass hm
  exact ⟨rows,member,trans iso normalize⟩

end E19CensusAdvance
#print axioms E19CensusAdvance.advance
