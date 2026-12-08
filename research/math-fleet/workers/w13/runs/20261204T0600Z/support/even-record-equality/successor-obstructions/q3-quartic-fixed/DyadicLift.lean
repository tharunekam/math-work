import Mathlib
namespace W13QuarticLift

-- Copied pairing proof from verified W13 Mod17BranchPrime.lean.
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

/-- The exact polynomial identity underlying the quartic bit lift. -/
theorem quartic_toggle (w z : ℕ) :
    ∃ c : ℕ, (2*w+1+4*z)^4 = (2*w+1)^4 + 16*z + 32*z*c := by
  refine ⟨4*w^3+6*w^2+3*w+3*z*(2*w+1)^2+8*z^2*(2*w+1)+8*z^3, ?_⟩
  ring

abbrev ShiftPass (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → (n-k).divisors.card ≤ k+2

/-- A high dyadic valuation at the specified actual shift forces failure. -/
theorem dyadic_shift_excess {n h : ℕ} (hh : 0 < h)
    (hd : 2^(h+1) ∣ n-2*h) (hs : (2^(h+1))^2+2*h < n) :
    ¬ ShiftPass n := by
  intro hp
  have hlow := divisor_pair_lower hd (show (2^(h+1))*(2^(h+1)) < n-2*h by
    rw [← pow_two]; omega)
  have hc : (2^(h+1) : ℕ).divisors.card = h+2 := by
    rw [Nat.divisors_prime_pow Nat.prime_two]
    simp [Nat.add_assoc]
  rw [hc] at hlow
  have hu := hp (2*h) (by omega) (by omega)
  omega

/-- The attained-score comparison only needs the actual successor budget. -/
theorem strict_score_excess {r n h T : ℕ} (hscore : r+T=n+2)
    (hs : r<n-2*h) (hl : 2*h+2 < (n-2*h).divisors.card) :
    r+T < (n-2*h)+(n-2*h).divisors.card := by omega

-- Only small finite arithmetic, not a formal proof of Dirichlet or the full sieve.
theorem quartic_residues_mod64 : ∀ a : Fin 16, a.val%2=1 →
    a.val^4%64 ∈ ([1,17,33,49] : List ℕ) := by decide

#print axioms quartic_toggle
#print axioms dyadic_shift_excess
#print axioms strict_score_excess
#print axioms quartic_residues_mod64
end W13QuarticLift
