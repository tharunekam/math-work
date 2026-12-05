module

public import RankLift

public section

namespace A154258.Strides

variable {R : Type*} [CommRing R]

/-- Equality of two consecutive Fibonacci residues can be propagated backwards. -/
private theorem equal_state_zero (a d : ℕ) :
    (Nat.fib (a+d) : R) = (Nat.fib a : R) →
    (Nat.fib (a+d+1) : R) = (Nat.fib (a+1) : R) → (Nat.fib d : R) = 0 := by
  induction a with
  | zero => intro h _; simpa using h
  | succ a ih =>
    intro hx hy
    have hx' : (Nat.fib (a+d+1) : R) = (Nat.fib (a+1) : R) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_right_comm a 1 d] using hx
    have hy' : (Nat.fib (a+d+2) : R) = (Nat.fib (a+2) : R) := by
      simpa only [Nat.succ_eq_add_one, Nat.add_right_comm a 1 d, Nat.add_assoc] using hy
    rw [Nat.fib_add_two, Nat.fib_add_two, Nat.cast_add, Nat.cast_add] at hy'
    exact ih (by linear_combination hy' - hx') hx'

/-- A short segment at an even stride hits any one prescribed value at most twice
if its nonzero index differences have nonzero Fibonacci residues. -/
theorem short_fiber [IsDomain R] [DecidableEq R] (s D J : ℕ) (bad : R)
    (hd : D % 2 = 0) (hfree : ∀ k, 0 < k → k < J → (Nat.fib (k*D) : R) ≠ 0) :
    ((Finset.range J).filter (fun i => (Nat.fib (s+i*D) : R) = bad)).card ≤ 2 := by
  apply A154258.Lifting.fiber_card_le_two (Finset.range J) (fun i => s+i*D) bad
  · intro i _ j _
    simp [Nat.add_mod, Nat.mul_mod, hd]
  · have unequal (i j : ℕ) (hij : i < j) (hj : j < J)
        (he : ((Nat.fib (s+i*D) : R), (Nat.fib (s+i*D+1) : R)) =
          ((Nat.fib (s+j*D) : R), (Nat.fib (s+j*D+1) : R))) : False := by
      have hstep : s+i*D+(j-i)*D = s+j*D := calc
        _ = s+(i+(j-i))*D := by ring
        _ = _ := by rw [show i+(j-i)=j by omega]
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply hfree (j-i) (by omega) (by omega)
      apply equal_state_zero (s+i*D) ((j-i)*D)
      · rw [hstep]; exact h1.symm
      · rw [hstep]; exact h2.symm
    intro i hi j hj he
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact (unequal i j h hj' he).elim
    · exact h
    · exact (unequal j i h hi' he.symm).elim

/-- Two arbitrary forbidden residues in possibly different domains leave a
common survivor among five equally spaced indices. -/
theorem five_escape {S : Type*} [CommRing S] [IsDomain S] [DecidableEq S]
    [IsDomain R] [DecidableEq R] (s D : ℕ) (a : R) (b : S) (hd : D % 2 = 0)
    (hR : ∀ k, 0 < k → k < 5 → (Nat.fib (k*D) : R) ≠ 0)
    (hS : ∀ k, 0 < k → k < 5 → (Nat.fib (k*D) : S) ≠ 0) :
    ∃ i < 5, (Nat.fib (s+i*D) : R) ≠ a ∧ (Nat.fib (s+i*D) : S) ≠ b := by
  let A := (Finset.range 5).filter (fun i => (Nat.fib (s+i*D) : R) = a)
  let B := (Finset.range 5).filter (fun i => (Nat.fib (s+i*D) : S) = b)
  have hA : A.card ≤ 2 := short_fiber s D 5 a hd hR
  have hB : B.card ≤ 2 := short_fiber s D 5 b hd hS
  have hsmall : (A ∪ B).card < (Finset.range 5).card := by
    have h := Finset.card_union_le A B
    rw [Finset.card_range]
    omega
  obtain ⟨i,hi,h⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  exact ⟨i,Finset.mem_range.mp hi,
    fun hx => h (Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hi,hx⟩)),
    fun hy => h (Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hi,hy⟩))⟩

end A154258.Strides

#print axioms A154258.Strides.short_fiber
#print axioms A154258.Strides.five_escape
