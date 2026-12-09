module
public import Init

/-! A direct elementary proof of the least-prime-factor-square bound, stated
with the divisor characterization of natural primes in Mathlib's Nat.prime_def. -/

public section
namespace BoundedPrimeDivisors523Core

/-- The right-hand side of Mathlib's Nat.prime_def. -/
abbrev DivisorPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

private theorem has_prime_divisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p, DivisorPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases proper : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · obtain ⟨d,dn,no,ne⟩ := proper
      have dnle := Nat.le_of_dvd (by omega : 0 < n) dn
      have dpos : 0 < d := by
        by_cases h : d = 0
        · subst d
          simp at dn
          omega
        · omega
      obtain ⟨p,hp,pd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans pd dn⟩
    · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl _⟩
      intro d dn
      by_cases one : d = 1
      · exact Or.inl one
      · by_cases eq : d = n
        · exact Or.inr eq
        · exact False.elim (proper ⟨d,dn,one,eq⟩)

theorem prime_below_factor_square {b lower : Nat} (gt : 1 < b)
    (fac : ∀ p, DivisorPrime p → p ∣ b → lower ≤ p) (lt : b < lower^2) :
    DivisorPrime b := by
  refine ⟨gt, ?_⟩
  intro d db
  by_cases one : d=1
  · exact Or.inl one
  by_cases same : d=b
  · exact Or.inr same
  obtain ⟨j,split⟩ := db
  have dpos : 1 < d := by
    by_cases dz : d=0
    · simp [dz] at split
      omega
    · omega
  have jpos : 1 < j := by
    by_cases jz : j=0
    · simp [jz] at split
      omega
    · by_cases jo : j=1
      · simp [jo] at split
        omega
      · omega
  obtain ⟨p,hp,pd⟩ := has_prime_divisor d dpos
  obtain ⟨q,hq,qj⟩ := has_prime_divisor j jpos
  have ld : lower ≤ d := Nat.le_trans (fac p hp (Nat.dvd_trans pd ⟨j,split⟩))
    (Nat.le_of_dvd (by omega) pd)
  have lj : lower ≤ j := Nat.le_trans (fac q hq (Nat.dvd_trans qj (split ▸ Nat.dvd_mul_left j d)))
    (Nat.le_of_dvd (by omega) qj)
  have both := Nat.mul_le_mul ld lj
  have square : lower^2 ≤ b := by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,split] using both
  omega

theorem four_forms {a e b : Nat} (split : a=e*b) (small : e=1 ∨ e=7 ∨ e=13 ∨ e=19)
    (gt : 1 < b) (fac : ∀ p, DivisorPrime p → p∣b → 523≤p ∧ p%6=1)
    (lt : a<273529) : DivisorPrime b ∧ 523≤b ∧ b%6=1 ∧ (a=b ∨ a=7*b ∨ a=13*b ∨ a=19*b) := by
  have le : b ≤ a := split ▸ Nat.le_mul_of_pos_left b (by omega)
  have prime := prime_below_factor_square gt (fun p hp hd => (fac p hp hd).1) (Nat.lt_of_le_of_lt le lt)
  obtain ⟨big,res⟩ := fac b prime (Nat.dvd_refl b)
  refine ⟨prime,big,res,?_⟩
  rcases small with rfl | rfl | rfl | rfl
  · exact Or.inl (by simpa using split)
  · exact Or.inr (Or.inl split)
  · exact Or.inr (Or.inr (Or.inl split))
  · exact Or.inr (Or.inr (Or.inr split))

theorem ordinary {a : Nat} (gt : 1<a) (fac : ∀ p, DivisorPrime p → p∣a → 523≤p ∧ p%6=1)
    (lt : a<273529) : DivisorPrime a ∧ 523≤a ∧ a%6=1 := by
  have prime := prime_below_factor_square gt (fun p hp hd => (fac p hp hd).1) lt
  exact ⟨prime,fac a prime (Nat.dvd_refl a)⟩

end BoundedPrimeDivisors523Core
