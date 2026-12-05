import BatchRoute

/-! A legal switch permutes the bits, including the bits in any semantic labelling of the ports. -/
namespace W40BitRoute

def legal (s : Stage) : Prop := s.2 &&& (s.2 >>> s.1) = 0

def wire (s : Stage) (i : Nat) : Nat :=
  if s.2.testBit i then i + s.1
  else if s.1 ≤ i ∧ s.2.testBit (i-s.1) = true then i-s.1 else i

theorem no_next {s : Stage} (h : legal s) {i : Nat} (start : s.2.testBit i = true) :
    s.2.testBit (i+s.1) = false := by
  have zero := congrArg (fun n : Nat => n.testBit i) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, start, Bool.true_and, Nat.zero_testBit] at zero
  simpa only [Nat.add_comm i s.1] using zero

theorem switch_at {s : Stage} (h : legal s) (x i : Nat) :
    (switch x s).testBit i = x.testBit (wire s i) := by
  simp only [switch, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
             Nat.testBit_or, Nat.testBit_shiftLeft]
  rw [Nat.add_comm s.1 i]
  by_cases hprev : s.1 ≤ i
  · have same : s.1 + (i - s.1) = i := by omega
    cases lower : s.2.testBit i <;> cases upper : s.2.testBit (i-s.1)
    · simp [wire,lower,upper,hprev]
    · cases hi : x.testBit i <;> cases hj : x.testBit (i-s.1) <;> simp_all [wire]
    · cases hi : x.testBit i <;> cases hj : x.testBit (i+s.1) <;> simp_all [wire]
    · have absurd := no_next h upper
      rw [Nat.add_comm (i-s.1) s.1, same,lower] at absurd
      contradiction
  · cases lower : s.2.testBit i
    · simp [wire,lower,hprev]
    · cases hi : x.testBit i <;> cases hj : x.testBit (i+s.1) <;> simp_all [wire] <;> omega

theorem wire_involution {s : Stage} (ok : legal s) (i : Nat) : wire s (wire s i) = i := by
  cases f : s.2.testBit i
  · by_cases upper : s.1 ≤ i ∧ s.2.testBit (i-s.1) = true
    · have same : i - s.1 + s.1 = i := by omega
      simp_all [wire]
    · simp [wire,f,upper]
  · have low := no_next ok f
    simp [wire,f,low]

theorem switch_twice {s : Stage} (h : legal s) (n : Nat) : switch (switch n s) s = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [switch_at h, switch_at h, wire_involution h]

theorem forward_append (a b : List Stage) (n : Nat) :
    forward (a++b) n = forward b (forward a n) := by simp [forward]

theorem network_inverse (xs : List Stage) (ok : ∀ s ∈ xs, legal s) (n : Nat) :
    forward xs.reverse (forward xs n) = n := by
  induction xs generalizing n with
  | nil => rfl
  | cons s tail ih =>
    rw [List.reverse_cons, forward_append]
    change switch (forward tail.reverse (forward tail (switch n s))) s = n
    rw [ih (fun t h => ok t (List.mem_cons_of_mem _ h)), switch_twice (ok s (List.mem_cons_self ..))]

end W40BitRoute

#print axioms W40BitRoute.switch_at
#print axioms W40BitRoute.network_inverse
