module

public import QuadraticLower
public import Counting
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PrimeFin
import all Counting
public import LocalCriterion
import all LocalCriterion
import all Positive
import all QuadraticLower

public section

namespace A154258.Criterion

/-- Both bounds hold at every sufficiently large dyadic cutoff in an inhabited
unsupported class. The cardinality counts distinct represented integers. -/
theorem unsupported_dyadic_bounds {M r : ℕ} (hM : 0 < M) (hu : Unsupported M r)
    (hseed : ∃ n : ℕ, n ≡ r [MOD M] ∧ Rep n) :
    ∃ C D : ℕ, 0 < D ∧ ∀ b ≥ C,
      ((b - C) / D) ^ 2 ≤ (representedThrough M r (2 ^ b)).card ∧
      (representedThrough M r (2 ^ b)).card ≤ (M.primeFactors.filter (fun p => p % 2 = 1)).card * (2 * (b + 1) + 2)^2 := by
  classical
  obtain ⟨C,D,hD,hlow⟩ := quadratic_lower_dyadic hM.ne' hseed
  refine ⟨C,D,hD,?_⟩
  intro b hb
  refine ⟨hlow b hb,?_⟩
  let P := M.primeFactors.filter (fun p => p % 2 = 1)
  calc
    _ ≤ (Counting.candidates P (b + 1)).card := by
      apply Finset.card_le_card
      intro n hn
      change n ∈ (Finset.range (2 ^ b + 1)).filter (fun n => n ≡ r [MOD M] ∧ Rep n) at hn
      obtain ⟨hlt,hr,p,s,t,hp,hpo,hs,ht,ho,he⟩ := Finset.mem_filter.mp hn
      have hbad : ¬ p.Coprime M := fun hc => hu ⟨p,s,t,hc,hs,ht,ho,he.symm ▸ hr⟩
      have hpP : p ∈ P := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_iff_not_coprime.mpr hbad, hM.ne'⟩, Nat.odd_iff.mp hpo⟩
      have hsize := Finset.mem_range.mp hlt
      have hpos : 0 < (2 : ℕ) ^ b := pow_pos (by decide) _
      apply Counting.mem_candidates (p := p) (s := s) (t := t) _ hpP ⟨hp,hpo,hs,ht,ho,he⟩
      rw [pow_succ]
      omega
    _ ≤ _ := Counting.card_candidates_le P (b + 1)

private theorem card_through_mono (M r : ℕ) {x y : ℕ} (h : x ≤ y) :
    (representedThrough M r x).card ≤ (representedThrough M r y).card := by
  classical
  apply Finset.card_le_card
  intro n hn
  change n ∈ (Finset.range (x + 1)).filter (fun n => n ≡ r [MOD M] ∧ Rep n) at hn
  obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans_le (Nat.succ_le_succ h)),hr⟩

/-- Logarithmic-square bounds at every numerical cutoff X above the threshold.
Here Nat.log is the integer part of the base-two logarithm. -/
theorem unsupported_log_bounds {M r : ℕ} (hM : 0 < M) (hu : Unsupported M r)
    (hseed : ∃ n : ℕ, n ≡ r [MOD M] ∧ Rep n) :
    ∃ C D : ℕ, 0 < D ∧ ∀ X ≥ 2 ^ C,
      ((Nat.log 2 X - C) / D) ^ 2 ≤ (representedThrough M r X).card ∧
      (representedThrough M r X).card ≤ (M.primeFactors.filter (fun p => p % 2 = 1)).card *
        (2 * (Nat.log 2 X + 2) + 2)^2 := by
  obtain ⟨C,D,hD,hdyad⟩ := unsupported_dyadic_bounds hM hu hseed
  refine ⟨C,D,hD,?_⟩
  intro X hX
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hX
  have hsmall := Nat.pow_log_le_self 2 (ne_of_gt ((pow_pos (by decide : 0 < 2) C).trans_le hX))
  have hlarge := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
  exact ⟨(hdyad _ hlog).1.trans (card_through_mono M r hsmall),
    (card_through_mono M r hlarge).trans (hdyad _ (hlog.trans (Nat.le_succ _))).2⟩

end A154258.Criterion

#print axioms A154258.Criterion.unsupported_dyadic_bounds

#print axioms A154258.Criterion.unsupported_log_bounds
