import W9061584.Evaluator
import W9061584.OrderedTail

namespace W9061584.Search

private theorem factor_bound {p b : ℕ} (hp : p.Prime) (ts : List ℕ)
    (hc : ts.all (fun t => decide (0 < t ∧ t ≤ b)) = true) (hd : p ∣ ts.prod) :
    p ≤ b := by
  induction ts with
  | nil => exact False.elim (hp.not_dvd_one hd)
  | cons t ts ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with ht | hts
    · have ht' := of_decide_eq_true (List.all_eq_true.mp hc t (by simp))
      exact (Nat.le_of_dvd ht'.1 ht).trans ht'.2
    · apply ih _ hts
      exact List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp hc x (by simp [hx]))

private theorem lowProduct_bound {lo p : ℕ} (hp : p.Prime) (h : p ∣ lowProduct lo) :
    p < lo := by
  unfold lowProduct at h
  split at h
  next hh =>
    have hq := factor_bound (b := 97) hp [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] (by decide +kernel) h
    omega
  split at h
  next hh =>
    have hq := factor_bound (b := 53) hp [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53] (by decide +kernel) h
    omega
  split at h
  next hh =>
    have hq := factor_bound (b := 37) hp [2,3,5,7,11,13,17,19,23,29,31,37] (by decide +kernel) h
    omega
  split at h
  next hh =>
    have hq := factor_bound (b := 23) hp [2,3,5,7,11,13,17,19,23] (by decide +kernel) h
    omega
  split at h
  next hh =>
    have hq := factor_bound (b := 13) hp [2,3,5,7,11,13] (by decide +kernel) h
    omega
  split at h
  next hh =>
    have hq := factor_bound (b := 7) hp [2,3,5,7] (by decide +kernel) h
    omega
  split at h
  next hh =>
    have hq := factor_bound (b := 3) hp [2,3] (by decide +kernel) h
    omega
  exact False.elim (hp.not_dvd_one h)

theorem TailFactors.residualOK {lo m r z : ℕ} (h : TailFactors lo m r z) :
    W9061584.Search.residualOK lo r = true := by
  unfold W9061584.Search.residualOK
  apply decide_eq_true
  by_contra ne
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
  have hr := hd.trans (Nat.gcd_dvd_left _ _)
  have hm := hd.trans (Nat.gcd_dvd_right _ _)
  exact h.small_prime_free hp (lowProduct_bound hp hm) hr

end W9061584.Search
