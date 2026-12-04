import Mathlib

/- Requires WindowSweep and the general prime-token valuation. -/
open scoped BigOperators

namespace FleetCertificate

theorem windowTokenTake_member (ps : List ℕ) :
    ∀ d q, q ∈ windowTokenTake d ps → q ∈ ps := by
  induction ps with
  | nil => intro d q h; simp [windowTokenTake] at h
  | cons p ps ih =>
    intro d q h
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [windowTokenTake,if_pos used,List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun hq => Or.inr (ih _ _ hq))
    · simp only [windowTokenTake,if_neg used] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)

theorem windowRemove_member (ps : List ℕ) :
    ∀ d q, q ∈ removeCost d ps → q ∈ ps := by
  induction ps with
  | nil => intro d q h; simp [removeCost] at h
  | cons p ps ih =>
    intro d q h
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [removeCost,if_pos used] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)
    · simp only [removeCost,if_neg used,List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun hq => Or.inr (ih _ _ hq))

theorem windowTokenTake_prod (ps : List ℕ) (prime : ∀ q ∈ ps, q.Prime) :
    ∀ d, d ∣ ps.prod → (windowTokenTake d ps).prod = d := by
  induction ps with
  | nil =>
    intro d hd
    have de : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    simp [windowTokenTake,de]
  | cons p ps ih =>
    intro d hd
    have pp := prime p List.mem_cons_self
    have rest : ∀ q ∈ ps, q.Prime := fun q hq => prime q (List.mem_cons_of_mem _ hq)
    change d ∣ p * ps.prod at hd
    by_cases pd : p ∣ d
    · obtain ⟨b, rfl⟩ := pd
      have bp : b ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left pp.pos hd
      have used : 1 < p ∧ (p * b) % p = 0 := ⟨pp.one_lt,Nat.mod_eq_zero_of_dvd ⟨b,rfl⟩⟩
      rw [windowTokenTake, if_pos used, List.prod_cons, Nat.mul_div_cancel_left b pp.pos,
        ih rest b bp]
    · have smaller : d ∣ ps.prod := (pp.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_left hd
      have unused : ¬(1 < p ∧ d % p = 0) :=
        fun h => pd (Nat.dvd_of_mod_eq_zero h.2)
      rw [windowTokenTake,if_neg unused,ih rest d smaller]

theorem windowTokenTake_split (ps : List ℕ) :
    ∀ d, (windowTokenTake d ps).prod * (removeCost d ps).prod = ps.prod := by
  induction ps with
  | nil => intro d; simp [windowTokenTake,removeCost]
  | cons p ps ih =>
    intro d
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [windowTokenTake,removeCost,if_pos used,List.prod_cons]
      rw [Nat.mul_assoc,ih]
    · simp only [windowTokenTake,removeCost,if_neg used,List.prod_cons]
      calc
        (windowTokenTake d ps).prod * (p * (removeCost d ps).prod) =
          p * ((windowTokenTake d ps).prod * (removeCost d ps).prod) := by ring
        _ = _ := by rw [ih]

theorem window_cost_price (ps : List ℕ) (prime : ∀ q ∈ ps, q.Prime)
    (price : ℕ → ℚ) (d : ℕ) (divides : d ∣ ps.prod) :
    ((windowTokenTake d ps).map price).prod = FleetSeparableTokenBound.primeWeight price d :=
  (FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens price (windowTokenTake d ps) d
    (windowTokenTake_prod ps prime d divides)
    (fun q hq => prime q (windowTokenTake_member ps d q hq))).symm

end FleetCertificate
