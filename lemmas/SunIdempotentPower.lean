import Init

namespace SunIdempotentPower

/-- Among q+1 values taking only the residues 0 through q-1, two coincide. -/
private theorem finite_repeat (q : Nat) (f : Nat → Nat) (bounded : ∀ i ≤ q, f i < q) :
    ∃ i j, i < j ∧ j ≤ q ∧ f i = f j := by
  induction q generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (bounded 0 (by omega)))
  | succ q ih =>
    by_cases max : ∃ a ≤ q+1, f a=q
    · obtain ⟨a,ha,fa⟩ := max
      by_cases twice : ∃ i ≤ q+1, i ≠ a ∧ f i=q
      · obtain ⟨i,hi,diff,fi⟩ := twice
        by_cases lt : i<a
        · exact ⟨i,a,lt,ha,fi.trans fa.symm⟩
        · exact ⟨a,i,by omega,hi,fa.trans fi.symm⟩
      · let skip (i : Nat) := if i<a then i else i+1
        have within (i : Nat) (hi : i ≤ q) : skip i ≤ q+1 := by
          unfold skip; split <;> omega
        have different (i : Nat) : skip i ≠ a := by unfold skip; split <;> omega
        have small (i : Nat) (hi : i ≤ q) : f (skip i) < q := by
          have le := bounded (skip i) (within i hi)
          have ne : f (skip i) ≠ q := fun eq => twice ⟨skip i,within i hi,different i,eq⟩
          omega
        obtain ⟨i,j,lt,le,eq⟩ := ih (fun i => f (skip i)) small
        have ordered : skip i < skip j := by unfold skip; split <;> split <;> omega
        exact ⟨skip i,skip j,ordered,within j le,eq⟩
    · have small (i : Nat) (hi : i ≤ q) : f i < q := by
        have le := bounded i (by omega)
        have ne : f i ≠ q := fun eq => max ⟨i,by omega,eq⟩
        omega
      obtain ⟨i,j,lt,le,eq⟩ := ih f small
      exact ⟨i,j,lt,by omega,eq⟩

private theorem mul_congr {a b m : Nat} (h : a%m=b%m) (x : Nat) :
    x*a%m=x*b%m := by rw [Nat.mul_mod x a,h,← Nat.mul_mod]

/-- A positive idempotent exponent exists among the first Q powers,
including when the base shares factors with Q. -/
theorem exists_bounded (a Q : Nat) (positive : 0<Q) :
    ∃ T, 0<T ∧ T≤Q ∧ (a^T*a^T)%Q=a^T%Q := by
  obtain ⟨i,j,lt,le,eq⟩ := finite_repeat Q (fun n => a^n%Q)
    (fun _ _ => Nat.mod_lt _ positive)
  let d := j-i
  have hd : 0<d := by dsimp [d]; omega
  have step (b : Nat) (past : i≤b) : a^(b+d)%Q=a^b%Q := by
    have right : b+d=(b-i)+j := by dsimp [d]; omega
    calc
      _ = (a^(b-i)*a^j)%Q := by rw [right,Nat.pow_add]
      _ = (a^(b-i)*a^i)%Q := mul_congr eq.symm _
      _ = _ := by rw [← Nat.pow_add,Nat.sub_add_cancel past]
  let T := d*(j/d)
  have div := Nat.mod_add_div j d
  have rem := Nat.mod_lt j hd
  have Tgt : i<T := by dsimp [T]; dsimp [d] at *; omega
  have Tle : T≤j := by dsimp [T]; omega
  have repeat_steps (k : Nat) : a^(T+d*k)%Q=a^T%Q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (step (T+d*k) (by omega)).trans ih
  refine ⟨T,by omega,by omega,?_⟩
  rw [← Nat.pow_add]
  exact repeat_steps (j/d)

/-- An idempotent residue has the same residue at all its positive powers. -/
theorem positive_powers {x Q : Nat} (h : (x*x)%Q=x%Q) (k : Nat) :
    x^(k+1)%Q=x%Q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ x (k+1), Nat.mul_comm]
    exact (mul_congr ih x).trans h

theorem common_residue (a Q : Nat) (positive : 0<Q) :
    ∃ T, 0<T ∧ T≤Q ∧ ∀ k, 0<k → a^(T*k)%Q=a^T%Q := by
  obtain ⟨T,ht,le,idem⟩ := exists_bounded a Q positive
  refine ⟨T,ht,le,?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ k => rw [Nat.pow_mul]; exact positive_powers idem k

end SunIdempotentPower
