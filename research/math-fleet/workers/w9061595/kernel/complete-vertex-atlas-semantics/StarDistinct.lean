import StarChartCheck

namespace E19Star
open EFL11.Cyclic EFL11.PaletteCheck

private theorem arm_cases {left right spare q i : Nat} (cov : covers (left ||| right) spare q = true)
    (hi : i ∈ pairsOf q) :
    chosenEnd left right i = (edge i).1 ∨ chosenEnd left right i = (edge i).2 ∨
       chosenEnd left right i = 10 ∧ (q &&& spare).testBit i = true := by
  obtain ⟨_,bit⟩ := List.mem_filter.mp hi
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at cov
  have allBits := EFL11.MaskCore.subset_bit cov.1 bit
  by_cases l : left.testBit i = true
  · exact Or.inl (by simp [chosenEnd,l])
  by_cases r : right.testBit i = true
  · exact Or.inr (Or.inl (by simp [chosenEnd,l,r]))
  · have sp : spare.testBit i = true := by simpa [Nat.testBit_or,l,r] using allBits
    exact Or.inr (Or.inr ⟨by simp [chosenEnd,l,r],by simp [Nat.testBit_and,bit,sp]⟩)

theorem arm_colors_distinct {labels : List Nat} {left right spare q i j : Nat}
    (injective : Function.Injective (lab labels)) (cov : covers (left ||| right) spare q = true)
    (hi : i ∈ pairsOf q) (hj : j ∈ pairsOf q) (ne : i ≠ j)
    (distinct : (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
      (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2) :
    (chartRow labels left right i).2 ≠ (chartRow labels left right j).2 := by
  have bi := edge_bounds (List.mem_range.mp (List.mem_filter.mp hi).1)
  have bj := edge_bounds (List.mem_range.mp (List.mem_filter.mp hj).1)
  have ci := arm_cases cov hi
  have cj := arm_cases cov hj
  have inRange {k : Nat} (hk : k ∈ pairsOf q) : chosenEnd left right k < 11 := by
    have b := edge_bounds (List.mem_range.mp (List.mem_filter.mp hk).1)
    rcases arm_cases cov hk with h | h | ⟨h,_⟩ <;> omega
  intro equal
  have pc := injective (add_left_cancel
    (show lab labels (pointOf 10) + lab labels (tailPoint left right i) =
      lab labels (pointOf 10) + lab labels (tailPoint left right j) from equal))
  have clash : chosenEnd left right i = chosenEnd left right j := by
    have val := congrArg Fin.val pc
    simpa only [tailPoint,pointOf,Nat.mod_eq_of_lt (inRange hi),Nat.mod_eq_of_lt (inRange hj)] using val
  simp only [covers,Bool.and_eq_true] at cov
  obtain ⟨ll,lr,rl,rr⟩ := distinct
  rcases ci with li | ri | ⟨pi,si⟩ <;> rcases cj with lj | rj | ⟨pj,sj⟩ <;>
    first | exact ne (atMostOne_unique cov.2 si sj) | omega

end E19Star
