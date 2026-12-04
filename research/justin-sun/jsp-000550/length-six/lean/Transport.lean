import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Lean.Elab.Tactic.Omega
import FormalConjecturesForMathlib.Algebra.GCDMonoid.Finset

/-!
# Necessary transport constraints for Erdős 677 / JSP-000550

These are independently proved necessary conditions for a hypothetical collision.
They do not prove or refute the full conjecture.
-/

namespace JSP550Transport

open Finset

theorem primePower_dvd_lcm_iff (s : Finset ℕ) (hs : s.Nonempty)
    (hpos : ∀ a ∈ s, a ≠ 0) (p e : ℕ) (hp : p.Prime) :
    p ^ e ∣ s.lcm id ↔ ∃ a ∈ s, p ^ e ∣ a := by
  constructor
  · intro h
    have hzero : s.lcm id ≠ 0 := Finset.lcm_ne_zero_iff.mpr hpos
    have he := (hp.pow_dvd_iff_le_factorization hzero).mp h
    rw [Finset.factorization_lcm (f := id) hpos p] at he
    obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup s hs (fun a => a.factorization p)
    refine ⟨a, ha, (hp.pow_dvd_iff_le_factorization (hpos a ha)).mpr ?_⟩
    change e ≤ s.sup (fun a => a.factorization p) at he
    simpa only [heq] using he
  · rintro ⟨a, ha, hpa⟩
    exact hpa.trans (Finset.dvd_lcm ha)

theorem primePower_dvd_interval_iff (n k p e : ℕ) (hk : 0 < k) (hp : p.Prime) :
    p ^ e ∣ lcmInterval n k ↔ ∃ a, n < a ∧ a ≤ n + k ∧ p ^ e ∣ a := by
  unfold lcmInterval
  rw [primePower_dvd_lcm_iff (Ioc n (n+k))
    ⟨n+1, by simp only [mem_Ioc]; omega⟩
    (by intro a ha; simp only [mem_Ioc] at ha; omega) p e hp]
  simp only [mem_Ioc, and_assoc]

/-- Every prime power in a common interval LCM occurs as a divisor of a positive
cross difference between the two intervals. -/
theorem primePower_transport {m n k p e : ℕ} (hk : 0 < k)
    (hsep : n + k ≤ m) (heq : lcmInterval m k = lcmInterval n k)
    (hp : p.Prime) (hdvd : p ^ e ∣ lcmInterval n k) :
    ∃ d, m - n - k < d ∧ d ≤ m - n + k - 1 ∧ p ^ e ∣ d := by
  obtain ⟨a, ha, hak, hpa⟩ := (primePower_dvd_interval_iff n k p e hk hp).mp hdvd
  have hdvd' : p ^ e ∣ lcmInterval m k := by rw [heq]; exact hdvd
  obtain ⟨b, hb, hbk, hpb⟩ := (primePower_dvd_interval_iff m k p e hk hp).mp hdvd'
  refine ⟨b-a, by omega, by omega, Nat.dvd_sub hpb hpa⟩

/-- A hypothetical common LCM divides the LCM of the `2*k-1` possible positive
cross differences. The statement is uniform in all interval parameters. -/
theorem common_lcm_dvd_difference_interval {m n k : ℕ} (hk : 0 < k)
    (hsep : n + k ≤ m) (heq : lcmInterval m k = lcmInterval n k) :
    lcmInterval n k ∣ lcmInterval (m - n - k) (2*k-1) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hdvd
  obtain ⟨d, hdlo, hdhi, hpd⟩ := primePower_transport hk hsep heq hp hdvd
  apply hpd.trans
  apply Finset.dvd_lcm (f := id)
  simp only [mem_Ioc]
  constructor
  · exact hdlo
  · omega

/-- In particular, each prime power in a common LCM is bounded by the largest
possible cross difference. -/
theorem primePower_le_difference_width {m n k p e : ℕ} (hk : 0 < k)
    (hsep : n + k ≤ m) (heq : lcmInterval m k = lcmInterval n k)
    (hp : p.Prime) (hdvd : p ^ e ∣ lcmInterval n k) :
    p ^ e ≤ m - n + k - 1 := by
  obtain ⟨d, hdlo, hdhi, hpd⟩ := primePower_transport hk hsep heq hp hdvd
  exact (Nat.le_of_dvd (by omega) hpd).trans hdhi

/-- Each earlier term divides the LCM of its own `k` cross differences. -/
theorem earlier_term_dvd_cross_row {m n k a : ℕ} (hk : 0 < k)
    (hsep : n + k ≤ m) (heq : lcmInterval m k = lcmInterval n k)
    (ha : n < a) (hak : a ≤ n + k) :
    a ∣ lcmInterval (m - a) k := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpa
  have hpal : p ^ e ∣ lcmInterval n k :=
    hpa.trans (Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨ha, hak⟩))
  have hpbl : p ^ e ∣ lcmInterval m k := by rw [heq]; exact hpal
  obtain ⟨b, hb, hbk, hpb⟩ := (primePower_dvd_interval_iff m k p e hk hp).mp hpbl
  apply (primePower_dvd_interval_iff (m - a) k p e hk hp).mpr
  exact ⟨b-a, by omega, by omega, Nat.dvd_sub hpb hpa⟩

/-- Each later term divides the LCM of its own `k` cross differences. -/
theorem later_term_dvd_cross_row {m n k b : ℕ} (hk : 0 < k)
    (hsep : n + k ≤ m) (heq : lcmInterval m k = lcmInterval n k)
    (hb : m < b) (hbk : b ≤ m + k) :
    b ∣ lcmInterval (b - n - k - 1) k := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp hpb
  have hpbl : p ^ e ∣ lcmInterval m k :=
    hpb.trans (Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨hb, hbk⟩))
  have hpal : p ^ e ∣ lcmInterval n k := by rw [← heq]; exact hpbl
  obtain ⟨a, ha, hak, hpa⟩ := (primePower_dvd_interval_iff n k p e hk hp).mp hpal
  apply (primePower_dvd_interval_iff (b - n - k - 1) k p e hk hp).mpr
  exact ⟨b-a, by omega, by omega, Nat.dvd_sub hpb hpa⟩

/-- The first earlier term and the last later term share the same shorter
transport interval. -/
theorem boundary_terms_dvd_short_interval {m n k : ℕ} (hk : 0 < k)
    (hsep : n + k ≤ m) (heq : lcmInterval m k = lcmInterval n k) :
    n + 1 ∣ lcmInterval (m - n - 1) k ∧
    m + k ∣ lcmInterval (m - n - 1) k := by
  constructor
  · have h := earlier_term_dvd_cross_row hk hsep heq (a := n+1)
      (by omega) (by omega)
    have hidx : m - (n + 1) = m - n - 1 := by omega
    rwa [hidx] at h
  · have h := later_term_dvd_cross_row hk hsep heq (b := m+k)
      (by omega) (by omega)
    have hidx : m + k - n - k - 1 = m - n - 1 := by omega
    rwa [hidx] at h

/-- The later interval of a hypothetical collision contains no prime power,
including the exponent-zero case. -/
theorem later_interval_contains_no_primePower {m n k p e : ℕ} (hk : 0 < k)
    (hsep : n + k ≤ m) (heq : lcmInterval m k = lcmInterval n k)
    (hp : p.Prime) : ¬ (m < p ^ e ∧ p ^ e ≤ m + k) := by
  rintro ⟨hqlo, hqhi⟩
  have hq : p ^ e ∣ lcmInterval m k :=
    Finset.dvd_lcm (f := id) (mem_Ioc.mpr ⟨hqlo, hqhi⟩)
  rw [heq] at hq
  obtain ⟨a, ha, hak, hpa⟩ := (primePower_dvd_interval_iff n k p e hk hp).mp hq
  have hqa : p ^ e ≤ a := Nat.le_of_dvd (by omega) hpa
  omega

#print axioms primePower_transport
#print axioms common_lcm_dvd_difference_interval
#print axioms primePower_le_difference_width
#print axioms earlier_term_dvd_cross_row
#print axioms later_term_dvd_cross_row
#print axioms boundary_terms_dvd_short_interval
#print axioms later_interval_contains_no_primePower

end JSP550Transport
