import Valuation

namespace E1052Fourth

private theorem force_prime {r N b e : ℕ} {S : Finset ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3)
    (hS : ∀ p ∈ S, p.Prime)
    (bal : N * (∏ p ∈ S, (p + 1)) = 2 ^ b * 3 ^ e * ∏ p ∈ S, p)
    (dv : r ∣ N * (∏ p ∈ S, (p + 1))) : r ∈ S := by
  rw [bal] at dv
  rcases hr.dvd_mul.mp dv with d | d
  · rcases hr.dvd_mul.mp d with d | d
    · rcases (Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow d) with eq | eq
      · exact (hr.ne_one eq).elim
      · exact (h2 eq).elim
    · rcases (Nat.dvd_prime Nat.prime_three).mp (hr.dvd_of_dvd_pow d) with eq | eq
      · exact (hr.ne_one eq).elim
      · exact (h3 eq).elim
  · obtain ⟨p, hp, hdiv⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp d
    rcases (Nat.dvd_prime (hS p hp)).mp hdiv with eq | eq
    · exact (hr.ne_one eq).elim
    · exact eq ▸ hp

theorem strip_core {a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) (h41 : 41 ∈ S)
    (hbal : (1 + 2 ^ a) * (1 + 3 ^ 4) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 3 ^ 4 * (∏ p ∈ S, p)) :
    ∃ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7) ∧
      (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) = 2 ^ (a - 4) * 3 ^ 3 * (∏ p ∈ T, p) := by
  have bal : ((2 ^ a + 1) * 82) * (∏ p ∈ S, (p + 1)) = 2 ^ (a + 1) * 3 ^ 4 * ∏ p ∈ S, p := by
    simpa only [Nat.add_comm 1, Nat.reducePow, Nat.reduceAdd] using hbal
  have h42 : 42 ∣ ∏ p ∈ S, (p + 1) := Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) h41
  have h7 : 7 ∈ S := force_prime (by decide) (by decide) (by decide) (fun p hp => (hS p hp).1) bal
    (dvd_mul_of_dvd_right (dvd_trans (show 7 ∣ 42 by decide) h42) _)
  let R := S.erase 41
  let T := R.erase 7
  have h7R : 7 ∈ R := Finset.mem_erase.mpr ⟨by decide, h7⟩
  refine ⟨T, ?_, ?_⟩
  · intro p hp
    have h := hS p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    exact ⟨h.1, h.2.1, h.2.2, Finset.ne_of_mem_erase hp⟩
  · have prodp : (∏ p ∈ S, p) = 41 * (7 * (∏ p ∈ T, p)) := by
      rw [← Finset.mul_prod_erase S (fun p : ℕ => p) h41]
      change 41 * (∏ p ∈ R, p) = _
      rw [← Finset.mul_prod_erase R (fun p : ℕ => p) h7R]
    have prods : (∏ p ∈ S, (p + 1)) = 42 * (8 * (∏ p ∈ T, (p + 1))) := by
      rw [← Finset.mul_prod_erase S (fun p : ℕ => p + 1) h41]
      change 42 * (∏ p ∈ R, (p + 1)) = _
      rw [← Finset.mul_prod_erase R (fun p : ℕ => p + 1) h7R]
    have power : (2 : ℕ) ^ (a + 1) = 32 * 2 ^ (a - 4) := by
      rw [show a + 1 = 5 + (a - 4) by omega, pow_add]; norm_num
    rw [prodp, prods, power] at bal
    nlinarith only [bal]

theorem terminal_budget {a : ℕ} {T : Finset ℕ} (odd : Odd a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7)
    (bal : (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) = 2 ^ (a - 4) * 3 ^ 3 * ∏ p ∈ T, p) :
    (T.filter (fun p => 3 ∣ p + 1)).card ≤ 2 := by
  have hne : 3 ∉ T := fun h => (hT 3 h).2.2.1 rfl
  have z : (2 : ZMod 3) ^ a + 1 = 0 := by rw [show (2 : ZMod 3) = -1 by decide, odd.neg_one_pow]; ring
  have dv : 3 ∣ 2 ^ a + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact z)
  have pos : 0 < (2 ^ a + 1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
  have exactVal : (2 ^ a + 1).factorization 3 + (∑ p ∈ T, (p + 1).factorization 3) = 3 := by
    calc
      _ = (if (3 : ℕ) = 3 then 3 else 0) + (if 3 ∈ T then 1 else 0) :=
        @balance_valuation (2 ^ a + 1) (a - 4) 3 3 3 T (Nat.succ_ne_zero _) Nat.prime_three
          (by decide) (fun p hp => (hT p hp).1) bal
      _ = 3 := by rw [if_pos rfl, if_neg hne]
  exact (supplier_count Nat.prime_three T).trans (by omega)

private theorem two_not_dvd_core {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7) :
    ¬ 2 ∣ (∏ p ∈ T, p) := by
  intro dv
  obtain ⟨p, hp, hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp dv
  rcases (Nat.dvd_prime (hT p hp).1).mp hd with h | h
  · omega
  · exact (hT p hp).2.1 h.symm

theorem small_exponents {a : ℕ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 7)
    (bal : (2 ^ a + 1) * (∏ p ∈ T, (p + 1)) = 2 ^ (a - 4) * 3 ^ 3 * ∏ p ∈ T, p) : a ≠ 5 ∧ a ≠ 7 := by
  have hodd := two_not_dvd_core hT
  constructor
  · rintro rfl
    have h11 : 11 ∈ T := force_prime (by decide) (by decide) (by decide) (fun p hp => (hT p hp).1) bal
      (dvd_mul_of_dvd_left (show 11 ∣ 2 ^ 5 + 1 by decide) _)
    have h12 : 12 ∣ ∏ p ∈ T, (p + 1) := Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) h11
    norm_num at bal
    omega
  · rintro rfl
    have h43 : 43 ∈ T := force_prime (by decide) (by decide) (by decide) (fun p hp => (hT p hp).1) bal
      (dvd_mul_of_dvd_left (show 43 ∣ 2 ^ 7 + 1 by decide) _)
    have h44 : 44 ∣ ∏ p ∈ T, (p + 1) := Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) h43
    have h11 : 11 ∈ T := force_prime (by decide) (by decide) (by decide) (fun p hp => (hT p hp).1) bal
      (dvd_mul_of_dvd_right (dvd_trans (show 11 ∣ 44 by decide) h44) _)
    let R := T.erase 43
    have h11R : 11 ∈ R := Finset.mem_erase.mpr ⟨by decide, h11⟩
    have prod' : (∏ p ∈ T, (p + 1)) = 44 * (12 * (∏ p ∈ R.erase 11, (p + 1))) := by
      rw [← Finset.mul_prod_erase T (fun p : ℕ => p + 1) h43]
      change 44 * (∏ p ∈ R, (p + 1)) = _
      rw [← Finset.mul_prod_erase R (fun p : ℕ => p + 1) h11R]
    rw [prod'] at bal
    norm_num at bal
    omega

end E1052Fourth

#print axioms E1052Fourth.strip_core
#print axioms E1052Fourth.terminal_budget
#print axioms E1052Fourth.small_exponents
