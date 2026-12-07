module
public import PackedWordLanes
public import PrefixPlaneSums

@[expose] public section
namespace W844.PackedWordLanes

def collect (data : Nat) : Nat :=
  let a := step 1 0x5555 0xaaaa data
  let b := step 2 0x3333 0xcccc a
  let c := step 4 0x0f0f 0xf0f0 b
  step 8 0x00ff 0xff00 c

def Valid (a n : Nat) : Prop := ∀ x, a ≤ x → x < a+n →
  collect x = W844.PrefixPlaneSums.rank x 16

def test (a n : Nat) : Bool :=
  (List.range n).all (fun i => Nat.beq (collect (a+i)) (W844.PrefixPlaneSums.rank (a+i) 16))

theorem valid_of_test (a n : Nat) (checked : test a n = true) : Valid a n := by
  intro x lo hi
  have h := (List.all_eq_true.mp checked) (x-a) (List.mem_range.mpr (by omega))
  change ((collect (a+(x-a))).beq (W844.PrefixPlaneSums.rank (a+(x-a)) 16)) = true at h
  rw [show a+(x-a)=x by omega] at h
  exact Nat.eq_of_beq_eq_true h

theorem valid_join (a n m : Nat) (lhs : Valid a n) (rhs : Valid (a+n) m) :
    Valid a (n+m) := by
  intro x lo hi
  by_cases middle : x < a+n
  · exact lhs x lo middle
  · exact rhs x (by omega) (by omega)

end W844.PackedWordLanes
#print axioms W844.PackedWordLanes.valid_of_test
