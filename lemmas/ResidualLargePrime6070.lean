import ResidualOddComplete6070

/-! An odd admissible exponent beyond the finite classification has a prime
divisor greater than 127 once the two remaining possible small squares are excluded. -/

namespace ResidualOddChains6070

/-- An arithmetical extraction requiring no structural assumptions on the integer. -/
theorem large_prime_of_small_divisors {a : ℕ} (large : 127 < a)
    (small : ∀ d : ℕ, d ∣ a → d ≤ 127 → d=1 ∨ d=7 ∨ d=13 ∨ d=19)
    (mix₁ : ¬(7 ∣ a ∧ 13 ∣ a)) (mix₂ : ¬(7 ∣ a ∧ 19 ∣ a))
    (mix₃ : ¬(13 ∣ a ∧ 19 ∣ a))
    (s₇ : ¬49 ∣ a) (s₁₃ : ¬169 ∣ a) (s₁₉ : ¬361 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a := by
  by_contra no
  have bounded {p : ℕ} (hp : p.Prime) (dp : p ∣ a) : p ≤ 127 := by
    by_contra h
    exact no ⟨p,hp,by omega,dp⟩
  have choice {p : ℕ} (hp : p.Prime) (dp : p ∣ a) : p=7 ∨ p=13 ∨ p=19 :=
    (small p dp (bounded hp dp)).resolve_left hp.ne_one
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  obtain ⟨m,hm⟩ := (show ∃ m : ℕ, a=p*m from dp)
  have mn : m ≠ 1 := by
    intro e
    have eq := hm.trans (show p*m=p by rw [e,mul_one])
    have ub := bounded hp dp
    omega
  obtain ⟨r,hr,rm⟩ := Nat.exists_prime_and_dvd mn
  have dr : r ∣ a := hm ▸ rm.trans (dvd_mul_left m p)
  have pair : p*r ∣ a := hm ▸ Nat.mul_dvd_mul_left p rm
  rcases choice hp dp with rfl | rfl | rfl <;>
    rcases choice hr dr with rfl | rfl | rfl
  all_goals first | exact s₇ pair | exact s₁₃ pair | exact s₁₉ pair |
    exact mix₁ ⟨dp,dr⟩ | exact mix₁ ⟨dr,dp⟩ | exact mix₂ ⟨dp,dr⟩ |
    exact mix₂ ⟨dr,dp⟩ | exact mix₃ ⟨dp,dr⟩ | exact mix₃ ⟨dr,dp⟩

/-- Only 169 and 361 remain as extra assumptions in the residual specialization. -/
theorem residual_large_prime {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a) (large : 127 < a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p))
    (s₁₃ : ¬169 ∣ a) (s₁₉ : ¬361 ∣ a) : ∃ p : ℕ, p.Prime ∧ 127 < p ∧ p ∣ a := by
  have at7 := seven_forces_eleven S ha hq avoid pr supply bal
  have at13 := thirteen_forces_683 S ha hq avoid pr supply bal
  have at19 := index_19_forces S ha hq avoid pr supply bal
  refine large_prime_of_small_divisors large (fun d hd ub => sharp_divisors_through_127 S ha hq avoid pr supply bal hd ub)
    ?_ ?_ ?_ (forty_nine_excluded S ha hq avoid pr supply bal) s₁₃ s₁₉
  · rintro ⟨v,w⟩
    have := at7 v
    have := at13 w
    omega
  · rintro ⟨v,w⟩
    have := at7 v
    have := at19 w
    omega
  · rintro ⟨v,w⟩
    have := at13 v
    have := at19 w
    omega

end ResidualOddChains6070
