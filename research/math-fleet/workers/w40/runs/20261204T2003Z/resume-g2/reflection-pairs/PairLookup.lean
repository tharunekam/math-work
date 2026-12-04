import PairData

namespace W40PairData
open W40Coloring W40Rules W40Reflection

def listed (n m : Nat) : Bool :=
  records.any (fun e => (left e == n) && (right e == m))

def closed (n m : Nat) : Bool := listed n m || listed m n

private theorem listed_target {n m : Nat} (found : listed n m = true) {h : Coloring}
    (hn : Holds h (cube n)) (hm : Holds (mirror h) (cube m)) : Target h := by
  obtain ⟨e,he,hmatches⟩ := List.any_eq_true.mp found
  have hl : left e = n := eq_of_beq (Bool.and_eq_true_iff.mp hmatches).1
  have hr : right e = m := eq_of_beq (Bool.and_eq_true_iff.mp hmatches).2
  intro hp h67 h78 h5 h8
  exact result he h hp (fixedUnits_hold h67 h78 h5 h8) (hl.symm ▸ hn) (hr.symm ▸ hm)

theorem target {n m : Nat} (found : closed n m = true) {h : Coloring}
    (hn : Holds h (cube n)) (hm : Holds (mirror h) (cube m)) : Target h := by
  rcases Bool.or_eq_true_iff.mp found with yes | yes
  · exact listed_target yes hn hm
  · apply target_mirror h
    exact listed_target yes hm (by simpa only [mirror_twice] using hn)

end W40PairData
#print axioms W40PairData.target
