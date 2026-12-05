import CheckpointPowerCertificate
import CertifiedPhaseBlocks

/-! Compact order certificates for archived prime-order phase rows. -/

namespace W91.CertifiedPhasePrimeRows

open W91.CheckpointPowerCertificate

structure Cut (R : Type*) where
  prime : ℕ
  multiplicity : ℕ
  trace : List (Bool × R)

private def factor {R : Type*} (c : Cut R) := c.prime ^ c.multiplicity

def cutOK {R : Type*} [Monoid R] [DecidableEq R] (x : R) (m : ℕ) (c : Cut R) : Bool :=
  decide (c.prime.Prime ∧ valid x 1 c.trace = true ∧ exponent 0 c.trace = m / c.prime ∧
    result 1 c.trace ≠ 1)

private theorem factor_of_dvd {R : Type*} {p : ℕ} (hp : p.Prime) (cs : List (Cut R))
    (hpr : ∀ c ∈ cs, c.prime.Prime) (hd : p ∣ (cs.map factor).prod) :
    ∃ c ∈ cs, c.prime = p := by
  induction cs with
  | nil =>
    have h1 : p = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact (hp.ne_one h1).elim
  | cons c cs ih =>
    change p ∣ c.prime ^ c.multiplicity * (cs.map factor).prod at hd
    rcases hp.dvd_mul.mp hd with hc | hs
    · have he := (Nat.prime_dvd_prime_iff_eq hp (hpr c (by simp))).mp
        (hp.dvd_of_dvd_pow hc)
      exact ⟨c, by simp, he.symm⟩
    · obtain ⟨d, hd', he⟩ := ih (fun a ha => hpr a (List.mem_cons_of_mem _ ha)) hs
      exact ⟨d, List.mem_cons_of_mem _ hd', he⟩

/-- Each distinct prime divisor is tested once; multiplicities certify completeness.
The supplied modular intermediate states are checked by `power_of_trace`. -/
theorem checks_of_traces {R : Type*} [Monoid R] [DecidableEq R] (x : R) (m : ℕ)
    (top : List (Bool × R)) (cs : List (Cut R))
    (hv : valid x 1 top = true) (hm : exponent 0 top = m) (ho : result 1 top = 1)
    (hn : (cs.map (fun c => c.prime ^ c.multiplicity)).prod = m)
    (hc : cs.all (cutOK x m) = true) : W91.FiniteRingCertificate.checks x m := by
  refine ⟨power_of_trace x top m 1 hv hm ho, ?_⟩
  intro p hp
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hall (c : Cut R) (hmem : c ∈ cs) :
      c.prime.Prime ∧ valid x 1 c.trace = true ∧ exponent 0 c.trace = m / c.prime ∧
        result 1 c.trace ≠ 1 := by
    exact of_decide_eq_true (List.all_eq_true.mp hc c hmem)
  obtain ⟨c,hmem,he⟩ := factor_of_dvd hp' cs (fun c h => (hall c h).1) (hn.symm ▸ hd)
  obtain ⟨_,hv',hm',hneq⟩ := hall c hmem
  have hpow := power_of_trace x c.trace (m / c.prime) (result 1 c.trace) hv' hm' rfl
  rw [← he, hpow]
  exact hneq

end W91.CertifiedPhasePrimeRows
