module

public import QuadraticLower
public import Counting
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
      (representedThrough M r (2 ^ b)).card ≤ (M + 1) * (2 * (b + 1) + 2)^2 := by
  classical
  obtain ⟨C,D,hD,hlow⟩ := quadratic_lower_dyadic hM.ne' hseed
  refine ⟨C,D,hD,?_⟩
  intro b hb
  refine ⟨hlow b hb,?_⟩
  let P := Finset.range (M + 1)
  calc
    _ ≤ (Counting.candidates P (b + 1)).card := by
      apply Finset.card_le_card
      intro n hn
      change n ∈ (Finset.range (2 ^ b + 1)).filter (fun n => n ≡ r [MOD M] ∧ Rep n) at hn
      obtain ⟨hlt,hr,p,s,t,hp,hpo,hs,ht,ho,he⟩ := Finset.mem_filter.mp hn
      have hbad : ¬ p.Coprime M := fun hc => hu ⟨p,s,t,hc,hs,ht,ho,he.symm ▸ hr⟩
      have hpP : p ∈ P := Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_of_dvd hM (hp.dvd_iff_not_coprime.mpr hbad)))
      have hsize := Finset.mem_range.mp hlt
      have hpos : 0 < (2 : ℕ) ^ b := pow_pos (by decide) _
      apply Counting.mem_candidates (p := p) (s := s) (t := t) _ hpP ⟨hp,hpo,hs,ht,ho,he⟩
      rw [pow_succ]
      omega
    _ ≤ _ := by simpa [P] using Counting.card_candidates_le P (b + 1)

end A154258.Criterion

#print axioms A154258.Criterion.unsupported_dyadic_bounds
