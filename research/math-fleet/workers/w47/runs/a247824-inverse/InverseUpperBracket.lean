import InversePrimeRank

namespace A247824Inverse

/-- The upper iteration uses the inclusive count because equality with the
candidate prime must remain eligible. -/
def upper (s n p u : ℕ) : ℕ := min u (Nat.primeCounting (s*(u+n)-p))

theorem self_rank (m : ℕ) (hm : 1≤m) :
    Nat.primeCounting (Nat.nth Nat.Prime (m-1))=m := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (m-1)+1)=m
  rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
  omega

theorem upper_preserves (s n p m u : ℕ) (hm : 1≤m) (hu : m≤u)
    (possible : Nat.nth Nat.Prime (m-1)+p≤s*(m+n)) : m≤upper s n p u := by
  have price := Nat.mul_le_mul_left s (Nat.add_le_add_right hu n)
  have lePrice : Nat.nth Nat.Prime (m-1)≤s*(u+n)-p := by omega
  exact le_min hu ((self_rank m hm).symm.le.trans (Nat.monotone_primeCounting lePrice))

theorem upper_iterate_preserves (s n p m : ℕ) (hm : 1≤m)
    (possible : Nat.nth Nat.Prime (m-1)+p≤s*(m+n)) (t u : ℕ) (hu : m≤u) :
    m≤(upper s n p)^[t] u := by
  induction t generalizing u with
  | zero => exact hu
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (upper s n p u) (upper_preserves s n p m u hm hu possible)

theorem prime_at_price_iff (m x : ℕ) (hm : 1≤m) :
    Nat.nth Nat.Prime (m-1)=x ↔ Nat.primeCounting' x<m ∧ m≤Nat.primeCounting x := by
  constructor
  · rintro rfl
    rw [Nat.primeCounting'_nth_eq,self_rank m hm]
    omega
  · rintro ⟨lo,hi⟩
    have one : Nat.primeCounting' (x+1)=Nat.primeCounting x := rfl
    have hUpper : Nat.nth Nat.Prime (m-1)<x+1 :=
      (strict_rank_iff _ _).1 (by omega)
    have hLower : ¬Nat.nth Nat.Prime (m-1)<x := by
      intro h
      have rank := (strict_rank_iff _ _).2 h
      omega
    omega

#print axioms self_rank
#print axioms upper_preserves
#print axioms upper_iterate_preserves
#print axioms prime_at_price_iff
end A247824Inverse
