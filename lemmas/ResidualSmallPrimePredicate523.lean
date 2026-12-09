module

public import Init

/-! A natural number whose small prime divisors and pairwise products are
restricted has a nontrivial complementary factor supported on large primes. -/

public section

namespace ResidualSmallPrimePredicate523

private theorem split_small_factor {a : Nat}
    (pairs : ∀ u v : Nat, (u=7 ∨ u=13 ∨ u=19) → (v=7 ∨ v=13 ∨ v=19) → ¬ u*v ∣ a) :
    ∃ e b : Nat, (e=1 ∨ e=7 ∨ e=13 ∨ e=19) ∧ a=e*b ∧
      ∀ p : Nat, (p=7 ∨ p=13 ∨ p=19) → ¬ p ∣ b := by
  by_cases occurs : ∃ e : Nat, (e=7 ∨ e=13 ∨ e=19) ∧ e ∣ a
  · obtain ⟨e, he, b, split⟩ := occurs
    refine ⟨e, b, Or.inr he, split, ?_⟩
    intro p hp dp
    exact pairs e p he hp (split ▸ Nat.mul_dvd_mul_left e dp)
  · exact ⟨1, a, Or.inl rfl, by simp, fun p hp dp => occurs ⟨p, hp, dp⟩⟩

theorem factor {P : Nat → Prop} {a q : Nat} (large : 127 < a)
    (classify : ∀ {p : Nat}, P p → p ∣ a → p=7 ∨ p=13 ∨ p=19 ∨ (523≤p ∧ p%6=1))
    (sq₇ : ¬49 ∣ a) (sq₁₃ : ¬169 ∣ a) (sq₁₉ : ¬361 ∣ a)
    (at₇ : 7 ∣ a → q=11) (at₁₃ : 13 ∣ a → q=683) (at₁₉ : 19 ∣ a → q=43691) :
    ∃ e b : Nat, (e=1 ∨ e=7 ∨ e=13 ∨ e=19) ∧ a=e*b ∧ 1<b ∧
      ∀ p : Nat, P p → p ∣ b → 523 ≤ p ∧ p % 6 = 1 := by
  have pairs (u v : Nat) (su : u=7 ∨ u=13 ∨ u=19)
      (sv : v=7 ∨ v=13 ∨ v=19) : ¬ u*v ∣ a := by
    intro product
    have du := Nat.dvd_trans (Nat.dvd_mul_right u v) product
    have dv := Nat.dvd_trans (Nat.dvd_mul_left v u) product
    rcases su with rfl | rfl | rfl <;> rcases sv with rfl | rfl | rfl
    all_goals first
      | exact sq₇ product
      | exact sq₁₃ product
      | exact sq₁₉ product
      | have h₁ := at₇ (by assumption)
        have h₂ := at₁₃ (by assumption)
        omega
      | have h₁ := at₇ (by assumption)
        have h₂ := at₁₉ (by assumption)
        omega
      | have h₁ := at₁₃ (by assumption)
        have h₂ := at₁₉ (by assumption)
        omega
  obtain ⟨e,b,he,split,free⟩ := split_small_factor pairs
  have es : e ≤ 19 := by rcases he with rfl | rfl | rfl | rfl <;> decide
  have gt : 1 < b := by
    apply Nat.lt_of_not_ge
    intro bad
    have low := Nat.mul_le_mul_left e bad
    rw [Nat.mul_one, ← split] at low
    omega
  refine ⟨e,b,he,split,gt,?_⟩
  intro p hp pb
  have pa : p ∣ a := split ▸ Nat.dvd_trans pb (Nat.dvd_mul_left b e)
  rcases classify hp pa with
    h | h | h | substantial
  · exact (free p (Or.inl h) pb).elim
  · exact (free p (Or.inr (Or.inl h)) pb).elim
  · exact (free p (Or.inr (Or.inr h)) pb).elim
  · exact substantial


end ResidualSmallPrimePredicate523
