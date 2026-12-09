import E19CensusBound

namespace E19TripleParents
open E19CensusInduction E19CensusBound E19LayerWitness E19AutomaticExtension

def Triples (rows : List Nat) : Prop := ∀ m ∈ rows, (points m).length = 3

private theorem sizes {rows : List Nat} (legal : Legal rows) :
    ∀ m ∈ rows, 3 ≤ (points m).length ∧ (points m).length < 6 := by
  induction legal with
  | empty => simp
  | extend _ _ _ lower upper _ ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl | tail
    · exact ⟨Nat.le_trans (minimum_three _) lower,upper⟩
    · exact ih m tail

private theorem charged (s : Nat) {rows : List Nat} {m : Nat} (member : m ∈ rows)
    (eq : (points m).length = s) : 0 < ofSize s rows := by
  induction rows with
  | nil => simp at member
  | cons h t ih =>
    rcases List.mem_cons.mp member with same | more
    · subst h
      simp [ofSize,List.countP_cons,eq]
    · have pos := ih more
      simp only [ofSize,List.countP_cons] at *
      omega

private theorem max_start (rows : List Nat) (n : Nat) :
    n ≤ rows.foldl (fun a m => max a (points m).length) n := by
  induction rows generalizing n with
  | nil => exact Nat.le_refl _
  | cons h t ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem max_member {m : Nat} (n : Nat) {rows : List Nat} (member : m ∈ rows) :
    (points m).length ≤ rows.foldl (fun a b => max a (points b).length) n := by
  induction rows generalizing n with
  | nil => simp at member
  | cons h t ih =>
    rcases List.mem_cons.mp member with same | more
    · subst h
      exact Nat.le_trans (Nat.le_max_right _ _) (max_start t _)
    · exact ih _ more

/-- Nine or more legal rows can have at most one nontriple. The arrival order
puts that row at the head, so deleting the head leaves only triples. -/
theorem tail {head : Nat} {old : List Nat} (legal : Legal (head :: old))
    (many : 9 ≤ (head :: old).length) : Triples old := by
  have prof := profile legal
  have atMost : ofSize 4 (head :: old) ≤ 1 := by omega
  have noFive : ofSize 5 (head :: old) = 0 := by omega
  have headRange := sizes legal head List.mem_cons_self
  have lower : minimum old ≤ (points head).length := by
    cases legal with | extend _ _ _ h _ _ => exact h
  intro m hm
  have range := sizes legal m (List.mem_cons_of_mem head hm)
  by_contra wrong
  have large : 4 ≤ (points m).length := by omega
  have headLarge := Nat.le_trans large (Nat.le_trans (max_member 3 hm) lower)
  have smaller : (points m).length ≠ 5 := by
    intro five
    have hit := charged 5 (List.mem_cons_of_mem head hm) five
    omega
  have headSmall : (points head).length ≠ 5 := by
    intro five
    have hit := charged 5 (rows := head :: old) List.mem_cons_self five
    omega
  have four : (points m).length = 4 := by omega
  have top : (points head).length = 4 := by omega
  have prior := charged 4 hm four
  have counted : ofSize 4 (head :: old) = ofSize 4 old + 1 := by
    simp [ofSize,List.countP_cons,top]
  omega

end E19TripleParents
#print axioms E19TripleParents.tail
