import Force127Gap
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Two possible initial supports when 127 is absent

The finite divisibility checks and product argument are from the shared
force-127 proof (blob f8fae1f3). The dichotomy records the exact support
lower bounds and the erased balance for the two branches of that proof.
-/

open scoped BigOperators

namespace Force127InitialCases

namespace FleetFiniteExclusions

theorem prime_dvd_product_iff (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ) :
    q ∣ ∏ r ∈ R, r ↔ ∃ r ∈ R, q ∣ r := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | @insert a R ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨r, Or.inr hr, h⟩
    · rintro ⟨r, hr, h⟩
      rcases hr with rfl | hr
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, h⟩

theorem prime_dvd_product_mem (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r) (hdiv : q ∣ ∏ r ∈ R, r) : q ∈ R := by
  obtain ⟨r, hr, hqr⟩ := (prime_dvd_product_iff q hq R).mp hdiv
  have hqeq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hR r hr)).mp hqr
  simpa [hqeq] using hr

theorem prime_factor_succ_mem (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r q : ℕ} (hr : r ∈ R) (hq : Nat.Prime q)
    (hq2 : ¬ q ∣ 2) (hqC : ¬ q ∣ 1062153) (hqr : q ∣ r + 1) : q ∈ R := by
  have hdprod : q ∣ ∏ s ∈ R, (s + 1) :=
    hqr.trans (Finset.dvd_prod_of_mem (fun s : ℕ => s + 1) hr)
  have hdleft : q ∣ (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) :=
    dvd_mul_of_dvd_right hdprod _
  rw [heq] at hdleft
  rcases hq.dvd_mul.mp hdleft with hdc | hdR
  · rcases hq.dvd_mul.mp hdc with hd2 | hdC
    · exact (hq2 (hq.dvd_of_dvd_pow hd2)).elim
    · exact (hqC hdC).elim
  · exact prime_dvd_product_mem q hq R hR hdR

end FleetFiniteExclusions

private def forbidden : Finset ℕ := {5,7,11,19,23,29,41,79}

private theorem forbidden_spec : ∀ q ∈ forbidden, q.Prime ∧ q < 107 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem range_spec : ∀ r : Fin 191, r.val.Prime → 107 ≤ r.val →
    r.val = 107 ∨ r.val = 127 ∨ ∃ q ∈ forbidden, q ∣ r.val+1 := by
  decide +kernel

private theorem gap (p : ℕ) (R : Finset ℕ) (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2^p+1)*(∏ r ∈ R, (r+1)) = 2^(p-20)*1062153*(∏ r ∈ R, r))
    (h107 : 107 ∉ R) (h127 : 127 ∉ R) : ∀ r ∈ R, 191 ≤ r := by
  intro r hr
  by_contra! small
  rcases range_spec ⟨r,small⟩ (primes r hr).1 (primes r hr).2 with eq | eq | ⟨q,hq,hd⟩
  · exact h107 (eq ▸ hr)
  · exact h127 (eq ▸ hr)
  · obtain ⟨qp,ql,q2,qc⟩ := forbidden_spec q hq
    have mem := FleetFiniteExclusions.prime_factor_succ_mem p R
      (fun s hs => (primes s hs).1) balance hr qp q2 qc hd
    exact (Nat.not_le_of_lt ql) (primes q mem).2

/-- Removing 107 leaves coefficient 4209273 and requires every remaining
prime to be at least 281. If 107 is absent, every support prime is at least 191. -/
theorem support_dichotomy (p : ℕ) (_hp : p.Prime) (big : 2 ^ 200 ≤ p)
    (_hmod : p % 3 = 2) (R : Finset ℕ) (primes : ∀ r ∈ R, r.Prime ∧ 107 ≤ r)
    (balance : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) (missing : 127 ∉ R) :
    (107 ∉ R ∧ ∀ r ∈ R, 191 ≤ r) ∨
    (107 ∈ R ∧ (∀ r ∈ R.erase 107, 281 ≤ r) ∧
      (2 ^ p + 1) * (∏ r ∈ R.erase 107, (r + 1)) =
      2 ^ (p - 22) * 4209273 * (∏ r ∈ R.erase 107, r)) := by
  by_cases member : 107 ∈ R
  · have large : 22 ≤ p := (show 22 ≤ 2 ^ 200 by decide).trans big
    have reduced := Force127Gap.FleetResidualStep.erase_balance p 20 2 27 39339 107 R
      (by decide) large member (by decide) balance
    change (2 ^ p + 1) * (∏ r ∈ R.erase 107, (r + 1)) =
      2 ^ (p - 22) * 4209273 * (∏ r ∈ R.erase 107, r) at reduced
    have bound := Force127Gap.FleetInitialSupport.member_lower_of_coefficient
      p 22 4209273 281 (R.erase 107) large
      (fun r hr => (primes r (Finset.mem_of_mem_erase hr)).1.pos)
      reduced (by intro r hr; norm_num; omega)
    exact Or.inr ⟨member, bound, reduced⟩
  · exact Or.inl ⟨member, gap p R primes balance member missing⟩

end Force127InitialCases
