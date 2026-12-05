import PrefixSemantics

/-! A cardinality-tree auxiliary atom states the real number of red even positions in an explicit interval. -/

namespace Green17ParityCNF
open Green17Prefix204

def even (f : Nat → Bool) (j : Nat) := f (2*j)
def gate (f : Nat → Bool) (s w k : Nat) := decide (k≤count (even f) s w)

theorem ge_of_true {f : Nat → Bool} {s w k : Nat} (h : gate f s w k=true) :
    k≤count (even f) s w := of_decide_eq_true h

theorem lt_of_false {f : Nat → Bool} {s w k : Nat} (h : gate f s w k=false) :
    count (even f) s w<k := by
  apply Nat.lt_of_not_ge
  intro e
  have yes : gate f s w k=true := decide_eq_true e
  rw [h] at yes
  contradiction

theorem zero (f : Nat → Bool) (s w : Nat) : gate f s w 0=true := by simp [gate]

theorem too_large (f : Nat → Bool) (s w k : Nat) (large : w<k) : gate f s w k=false := by
  have len := length_bound (even f) s w
  have no : ¬k≤count (even f) s w := by omega
  simp [gate,no]

theorem leaf_true (f : Nat → Bool) (s : Nat) (h : f (2*s)=true) : gate f s 1 1=true := by
  simp [gate,even,count,h]

theorem leaf_false (f : Nat → Bool) (s : Nat) (h : f (2*s)=false) : gate f s 1 1=false := by
  simp [gate,even,count,h]

theorem lower (f : Nat → Bool) (s w v i j k : Nat) (le : k≤i+j)
    (left : gate f s w i=true) (right : gate f (s+w) v j=true)
    (bad : gate f s (w+v) k=false) : False := by
  have a := ge_of_true left
  have b := ge_of_true right
  have c := lt_of_false bad
  have split := count_join (even f) s w v
  omega

theorem upper (f : Nat → Bool) (s w v i j : Nat)
    (left : gate f s w (i+1)=false) (right : gate f (s+w) v (j+1)=false)
    (bad : gate f s (w+v) (i+j+1)=true) : False := by
  have a := lt_of_false left
  have b := lt_of_false right
  have c := ge_of_true bad
  have split := count_join (even f) s w v
  omega

theorem capped (f : Nat → Bool) (h : count (even f) 0 139≤11) (z : gate f 0 139 12=true) : False := by
  have a := ge_of_true z
  omega

#print axioms lower
#print axioms upper
#print axioms capped
end Green17ParityCNF
