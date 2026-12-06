import W51ForcedPacked

/-! An arbitrary time-dependent driver can create at most a Fibonacci
number of western rows from a fixed starting row. A black boundary cell
makes the next row independent of that tick's driver. At a white
boundary cell the two possible successors have opposite boundary bits. -/
namespace W51.WallControlledRows

open W51.ForcedPacked

theorem edge (b : Bool) (x : Nat) :
    (tick b x).testBit 0=xor (x.testBit 1) (x.testBit 0 || b) :=
  (physical (fun _ => b) x).1 0

theorem blocked (x : Nat) (black : x.testBit 0=true) :
    tick true x=tick false x := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero => rw [edge,edge,black] <;> rfl
  | succ j =>
    exact ((physical (fun _ => true) x).2 0 j).trans
      ((physical (fun _ => false) x).2 0 j).symm

theorem split_edge (x : Nat) (white : x.testBit 0=false) :
    (tick true x).testBit 0= !(tick false x).testBit 0 := by
  rw [edge,edge,white]
  cases x.testBit 1 <;> rfl

def reach : Nat → Nat → List Nat
  | 0,x => [x]
  | n+1,x => if x.testBit 0 then reach n (tick false x)
    else reach n (tick false x)++reach n (tick true x)

theorem shift (w : Nat → Bool) (x k : Nat) :
    rows w x (k+1)=rows (fun t => w (t+1)) (tick (w 0) x) k := by
  induction k with
  | zero => rfl
  | succ k ih => change tick (w (k+1)) (rows w x (k+1))=_; rw [ih] <;> rfl

theorem complete (w : Nat → Bool) (x k : Nat) : rows w x k∈reach k x := by
  induction k generalizing w x with
  | zero => exact List.mem_cons_self
  | succ k ih =>
    rw [shift,reach]
    have next := ih (fun t => w (t+1)) (tick (w 0) x)
    cases h : x.testBit 0 with
    | true =>
      simp only [if_true]
      cases b : w 0 with
      | false => simpa only [b] using next
      | true => simpa only [b,blocked x h] using next
    | false =>
      simp only [Bool.false_eq_true,if_false,List.mem_append]
      cases b : w 0 with
      | false => exact Or.inl (by simpa only [b] using next)
      | true => exact Or.inr (by simpa only [b] using next)

/-- Capacities for a white or black current cell, in that order. -/
def capacity : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 => ((capacity n).1+(capacity n).2,(capacity n).1)

private theorem ordered (k : Nat) : (capacity k).2≤(capacity k).1 := by
  cases k with
  | zero => decide
  | succ k => change (capacity k).1≤(capacity k).1+(capacity k).2; omega

theorem bound (x k : Nat) :
    (reach k x).length≤(if x.testBit 0 then (capacity k).2 else (capacity k).1) := by
  induction k generalizing x with
  | zero => cases h : x.testBit 0 <;> simp [reach,capacity,h]
  | succ k ih =>
    have a := ih (tick false x)
    have b := ih (tick true x)
    cases h : x.testBit 0 with
    | true =>
      simp only [reach,h,if_true,capacity]
      cases v : (tick false x).testBit 0 with
      | false => simpa only [v,Bool.false_eq_true,if_false] using a
      | true => exact Nat.le_trans (by simpa only [v,if_true] using a) (ordered k)
    | false =>
      have flip := split_edge x h
      simp only [reach,h,Bool.false_eq_true,if_false,List.length_append,capacity]
      rw [flip] at b
      cases v : (tick false x).testBit 0 <;> simp only [v,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,if_false,if_true] at a b <;> omega

#print axioms blocked
#print axioms split_edge
#print axioms complete
#print axioms bound
end W51.WallControlledRows
