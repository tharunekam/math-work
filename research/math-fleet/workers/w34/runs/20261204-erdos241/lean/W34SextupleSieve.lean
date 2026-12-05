import Mathlib

/-! # A six-coordinate deletion estimate for opposite triple products -/

namespace W34SextupleSieve

open Finset

theorem pointwise (t : ℕ) (ht : t ≤ 6) :
    5 - 5 * (t : ℝ) + (t : ℝ) * ((t : ℝ) - 1) ≤
      (if t = 0 then (5 : ℝ) else 0) + (if t = 6 then (5 : ℝ) else 0) := by
  interval_cases t <;> norm_num

theorem summed {α : Type*} (T : Finset α) (bad : α → ℕ)
    (bounded : ∀ e ∈ T, bad e ≤ 6) :
    5 * (T.card : ℝ) - 5 * (∑ e ∈ T, (bad e : ℝ)) +
      (∑ e ∈ T, (bad e : ℝ) * ((bad e : ℝ) - 1)) ≤
      5 * (((T.filter (fun e => bad e = 0)).card : ℝ) +
        ((T.filter (fun e => bad e = 6)).card : ℝ)) := by
  classical
  have h := sum_le_sum (s := T) (fun e he => pointwise (bad e) (bounded e he))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  simpa [sum_ite_eq', sum_ite, mul_add, mul_comm] using h

theorem supersaturation {q h E total singles pairs live deleted : ℝ}
    (ht : q^3 - E ≤ total)
    (hs : singles ≤ 6 * q^2 * h + 6 * E)
    (hp : 30 * q * h^2 - 30 * E ≤ pairs)
    (hsieve : 5 * total - 5 * singles + pairs ≤ 5 * (live + deleted))
    (hd : deleted ≤ 2 * h^3) :
    2 * (q - h)^3 - q^3 - 13 * E ≤ live := by
  linarith only [ht, hs, hp, hsieve, hd]

theorem density_ceiling {q h E total singles pairs deleted : ℝ}
    (ht : q^3 - E ≤ total)
    (hs : singles ≤ 6 * q^2 * h + 6 * E)
    (hp : 30 * q * h^2 - 30 * E ≤ pairs)
    (hsieve : 5 * total - 5 * singles + pairs ≤ 5 * deleted)
    (hd : deleted ≤ 2 * h^3) :
    2 * (q - h)^3 ≤ q^3 + 13 * E := by
  have h0 := supersaturation (live := 0) ht hs hp (by simpa using hsieve) hd
  linarith only [h0]

end W34SextupleSieve
