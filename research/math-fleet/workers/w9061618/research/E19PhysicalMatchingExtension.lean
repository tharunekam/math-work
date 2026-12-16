import E19FreshMatching
import E19ExactPaletteTable
import E19MappedFamily

namespace E19PhysicalMatchingExtension
open E19Certificate E19MappedFamily

theorem decoded_append (left right : List Nat) :
    decoded (left ++ right) = decoded left ∪ decoded right := by
  ext A
  simp [decoded]

theorem mask_separation {m n : Nat} (apart : m &&& n = 0) :
    ¬ (decode m ∩ decode n).Nonempty := by
  rintro ⟨x,hx⟩
  have hm : m.testBit x.val = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
  have hn : n.testBit x.val = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
  have h := congrArg (fun z : Nat => z.testBit x.val) apart
  simp [Nat.testBit_and,hm,hn] at h

/-- A model for the remaining large blocks supplies twelve colors to every old
physical block. A matching of omitted large blocks takes the thirteenth. -/
theorem from_twelve {L : Family} {future old model : List Nat} {code : Nat}
    (represented : large L = decoded (future ++ old))
    (minimum : ∀ A ∈ L, 2 ≤ A.card)
    (linear : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1)
    (matching : ∀ m ∈ future, ∀ n ∈ future, m ≠ n → m &&& n = 0)
    (equiv : E19Unordered.Equivalent 12 old model)
    (checked : E19Packed.good 12 (model,code) = true) :
    E19FreshMatching.Proper 13 L := by
  classical
  let prior := L.filter fun A => A.card < 3 ∨ A ∈ decoded old
  have sub (A : Block) (ha : A ∈ prior) : A ∈ L := (Finset.mem_filter.mp ha).1
  have oldInL (A : Block) (ha : A ∈ decoded old) : A ∈ large L := by
    rw [represented,decoded_append]
    exact Finset.mem_union_right _ ha
  have masks : large prior = decoded old := by
    ext A
    constructor
    · intro ha
      obtain ⟨hp,big⟩ := Finset.mem_filter.mp ha
      rcases (Finset.mem_filter.mp hp).2 with small | present
      · exact False.elim ((Nat.not_lt_of_ge big) small)
      · exact present
    · intro ha
      obtain ⟨hL,big⟩ := Finset.mem_filter.mp (oldInL A ha)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hL,Or.inr ha⟩,big⟩
  obtain ⟨e,_,form⟩ := transport equiv
  have priorColored : E19FreshMatching.Proper 12 prior :=
    E19ExactPaletteTable.color_of_packed (by decide) (model,code) checked e.toEmbedding
      (by rw [masks]; exact form) (fun A ha => minimum A (sub A ha))
      (fun A ha B hb => linear A (sub A ha) B (sub B hb))
  have omitted (A : Block) (ha : A ∈ L) (outside : A ∉ prior) : A ∈ decoded future := by
    have largeA : 3 ≤ A.card := by
      apply Nat.le_of_not_gt
      intro small
      exact outside (Finset.mem_filter.mpr ⟨ha,Or.inl small⟩)
    have belongs : A ∈ large L := Finset.mem_filter.mpr ⟨ha,largeA⟩
    rw [represented,decoded_append] at belongs
    rcases Finset.mem_union.mp belongs with fresh | existing
    · exact fresh
    · exact False.elim (outside (Finset.mem_filter.mpr ⟨ha,Or.inr existing⟩))
  apply E19FreshMatching.extend priorColored
  intro A ha absentA B hb absentB diff
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (omitted A ha absentA))
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (omitted B hb absentB))
  exact mask_separation (matching m hm n hn (fun h => diff (congrArg decode h)))

end E19PhysicalMatchingExtension
#print axioms E19PhysicalMatchingExtension.decoded_append
#print axioms E19PhysicalMatchingExtension.mask_separation
#print axioms E19PhysicalMatchingExtension.from_twelve
