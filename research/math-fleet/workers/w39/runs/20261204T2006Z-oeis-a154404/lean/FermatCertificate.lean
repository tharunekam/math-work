import PrattSteps

namespace HouZengCertificate

open Finset OMA.S_oeis_a154404 HouZengPratt

/-- A Fermat failure establishes rejection without a factorization of the residual. -/
theorem rejected_of_fermat {r g : ℕ} (bad : (g : ZMod r) ^ r ≠ (g : ZMod r)) :
    Rejected r := by
  apply (rejected_iff r).mpr
  intro hp
  letI : Fact r.Prime := ⟨hp.1⟩
  exact bad (ZMod.pow_card (g : ZMod r))

theorem rejected_of_fermat_chain {r g : ℕ} (steps : List (Bool × ℕ))
    (hexp : finalExponent 0 steps = r) (hc : chainOK r g 1 steps = true)
    (bad : (finalValue 1 steps : ZMod r) ≠ (g : ZMod r)) : Rejected r := by
  apply rejected_of_fermat (g := g)
  have hpow := chain_sound r g 0 1 steps (by simp) hc
  rw [hexp] at hpow
  exact fun he => bad (hpow.symm.trans he)

/-- Each residual can carry a small-value proof, a proper divisor, or a Fermat witness. -/
inductive RejectionEvidence (r : ℕ) : Prop where
  | small (h : r < 3) : RejectionEvidence r
  | factor (d : ℕ) (hd : d ∣ r) (hlo : 2 ≤ d) (hhi : d < r) : RejectionEvidence r
  | fermat (g : ℕ) (steps : List (Bool × ℕ))
      (hexp : finalExponent 0 steps = r) (hc : chainOK r g 1 steps = true)
      (bad : (finalValue 1 steps : ZMod r) ≠ (g : ZMod r)) : RejectionEvidence r

theorem evidence_iff_rejected {r : ℕ} : RejectionEvidence r ↔ Rejected r := by
  constructor
  · intro h
    cases h with
    | small h => exact Or.inl h
    | factor d hd hlo hhi => exact Or.inr ⟨d, hd, hlo, hhi⟩
    | fermat g steps hexp hc bad => exact rejected_of_fermat_chain steps hexp hc bad
  · rintro (h | ⟨d, hd, hlo, hhi⟩)
    · exact .small h
    · exact .factor d hd hlo hhi

def MixedCertificate (n : ℕ) : Prop :=
  ∀ s ∈ Icc 2 (min (n + 1) (2 * Nat.log 2 n + 3)),
    ∀ t ∈ Icc 1 (min n (Nat.log 2 n + 1)), RejectionEvidence (residual n s t)

theorem a_zero_iff_mixed_certificate (n : ℕ) : a n = 0 ↔ MixedCertificate n := by
  rw [a_zero_iff_certificate]
  constructor
  · intro h s hs t ht
    exact evidence_iff_rejected.mpr (h s hs t ht)
  · intro h s hs t ht
    exact evidence_iff_rejected.mp (h s hs t ht)

theorem counterexample_of_mixed_certificate {n : ℕ} (hn : 4 < n) (hc : MixedCertificate n) :
    ¬ (∀ m : ℕ, 4 < m → 0 < a m) := by
  intro hmain
  have hz := (a_zero_iff_mixed_certificate n).mpr hc
  have hp := hmain n hn
  omega

end HouZengCertificate
