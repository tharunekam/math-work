import Init

/-! A four-state congruence obstruction for every large squarefree odd-support
cyclotomic part. Here the exponent of two in the binary valuation is t.
The two compulsory primes would be 2^t+1 and 4*2^(2^t)-3. -/

namespace SquarefreeSupplierCycle

private def States (x y z : Nat) : Prop :=
  (x=2 ∧ y=2 ∧ z=4) ∨ (x=1 ∧ y=4 ∧ z=5) ∨
  (x=2 ∧ y=3 ∧ z=3) ∨ (x=1 ∧ y=1 ∧ z=9)

private theorem next_state {x y z : Nat} (h : States x y z) :
    States ((x*2)%3) ((y*2)%5) ((z*z)%11) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> unfold States <;> decide

private theorem residues (n : Nat) :
    States ((2^(n+1))%3) ((2^(n+1))%5) ((2^(2^(n+1)))%11) := by
  induction n with
  | zero => unfold States; decide
  | succ n ih =>
    have advance := next_state ih
    have p3 : (2^(n+1+1))%3 = ((2^(n+1))%3*2)%3 := by
      rw [Nat.pow_succ]
      exact Nat.mul_mod _ _ _
    have p5 : (2^(n+1+1))%5 = ((2^(n+1))%5*2)%5 := by
      rw [Nat.pow_succ]
      exact Nat.mul_mod _ _ _
    have square : 2^(2^(n+1+1)) = 2^(2^(n+1))*2^(2^(n+1)) := by
      rw [Nat.pow_succ 2 (n+1),Nat.mul_two,Nat.pow_add]
    have p11 : (2^(2^(n+1+1)))%11 = (((2^(2^(n+1)))%11)*((2^(2^(n+1)))%11))%11 := by
      rw [square]
      exact Nat.mul_mod _ _ _
    rw [p3,p5,p11]
    exact advance

private theorem pow_dominates (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Every t≥3 has a properly composite compulsory integer. Each disjunct
specifies its divisor and its cofactor, so no primality library is required. -/
theorem squarefree_obstruction (t : Nat) (ht : 3≤t) :
    (∃ k : Nat, 1<k ∧ 2^t+1=3*k) ∨
    (∃ k : Nat, 1<k ∧ 2^t+1=5*k) ∨
    (∃ k : Nat, 1<k ∧ 4*2^(2^t)-3=11*k) := by
  cases t with
  | zero => omega
  | succ n =>
    let e := 2^(n+1)
    let X := 2^e
    have eg : 8 ≤ e := by
      have h : 3≤n+1 := ht
      obtain ⟨v, hv⟩ : ∃ v, n+1=3+v := ⟨n+1-3,by omega⟩
      change 8≤2^(n+1)
      rw [hv,Nat.pow_add]
      have z := pow_dominates v
      change 8 ≤ 8*2^v
      omega
    have h : States (e%3) (e%5) (X%11) := residues n
    have first (u : e%3=2) : ∃ k : Nat, 1<k ∧ e+1=3*k := by
      exact ⟨e/3+1,by omega,by omega⟩
    have second (u : e%5=4) : ∃ k : Nat, 1<k ∧ e+1=5*k := by
      exact ⟨e/5+1,by omega,by omega⟩
    have third (u : X%11=9) : ∃ k : Nat, 1<k ∧ 4*X-3=11*k := by
      exact ⟨4*(X/11)+3,by omega,by omega⟩
    rcases h with ⟨a,_,_⟩ | ⟨_,b,_⟩ | ⟨a,_,_⟩ | ⟨_,_,c⟩
    · exact Or.inl (first a)
    · exact Or.inr (Or.inl (second b))
    · exact Or.inl (first a)
    · exact Or.inr (Or.inr (third c))

end SquarefreeSupplierCycle
