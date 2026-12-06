import PathDictionary

/-! Stored paths certify both orientations of each excluded closing edge. -/

namespace W402.EndpointMasks

structure PathEntry where
  first : Nat
  last : Nat
  length : Nat
  bits : Nat

def PathEntry.checked (limit : Nat) (entry : PathEntry) (tail : List Nat) : Bool :=
  listed limit entry.first entry.last entry.length entry.bits tail &&
    decide (entry.length = 3 ∨ entry.length = 7 ∨ entry.length = 15)

def PathEntry.ends (graph start : Nat) (entry : PathEntry) : Nat :=
  if includes graph entry.bits then
    (if start = entry.first then 2^entry.last else 0) |||
      (if start = entry.last then 2^entry.first else 0)
  else 0

def blockedBy (bank : Nat → PathEntry) (ids : List Nat) (graph start : Nat) : Nat :=
  unionMasks (ids.map fun id => (bank id).ends graph start)

private theorem chosen_bit {x a b j : Nat} (hit : (if x = a then 2^b else 0 : Nat).testBit j = true) :
    x = a ∧ b = j := by
  by_cases same : x = a
  · rw [if_pos same, Nat.testBit_two_pow, decide_eq_true_eq] at hit
    exact ⟨same, hit⟩
  · simp [same] at hit

theorem blockedBy_sound (bank : Nat → PathEntry) (ids : List Nat) (neighbors : Nat → List Nat)
    {limit graph start last : Nat}
    (sound : ∀ u v, u < limit → v < limit → graph.testBit (undirectedSlot u v) = true → v ∈ neighbors u)
    (validated : ∀ i ∈ ids, ∃ tail, (bank i).checked limit tail = true)
    (hit : (blockedBy bank ids graph start).testBit last = true) :
    ∃ a b length, ((a = start ∧ b = last) ∨ (a = last ∧ b = start)) ∧
      (length = 3 ∨ length = 7 ∨ length = 15) ∧
      (endpoints neighbors length a (2^a)).testBit b = true := by
  obtain ⟨mask,chosen,positive⟩ := (member_unionMasks _ _).mp hit
  obtain ⟨index,member,rfl⟩ := List.mem_map.mp chosen
  obtain ⟨tail,ok⟩ := validated index member
  obtain ⟨listedPath,length⟩ := Bool.and_eq_true_iff.mp ok
  let entry := bank index
  change (entry.ends graph start).testBit last = true at positive
  cases present : includes graph entry.bits with
  | false => simp [PathEntry.ends, present] at positive
  | true =>
    refine ⟨entry.first, entry.last, entry.length, ?_, of_decide_eq_true length,
      listed_sound neighbors sound listedPath present⟩
    simp only [PathEntry.ends, present, if_true, Nat.testBit_or, Bool.or_eq_true_iff] at positive
    rcases positive with forward | backward
    · obtain ⟨left,right⟩ := chosen_bit forward
      exact Or.inl ⟨left.symm,right⟩
    · obtain ⟨right,left⟩ := chosen_bit backward
      exact Or.inr ⟨left,right.symm⟩

end W402.EndpointMasks

#print axioms W402.EndpointMasks.blockedBy_sound
