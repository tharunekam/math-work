import CliqueComponents
import Mathlib

namespace CliqueStability

/-- The full averaging bound even if few good internal pairs survive. -/
theorem min_mass {ι : Type*} (P : Finset ι) (w : ι → ℕ) (present : P.Nonempty) :
    ∃ p ∈ P, P.card * w p ≤ ∑ q ∈ P, w q := by
  classical
  let total := ∑ q ∈ P, w q
  by_contra! h
  have big : P.card * (total+1) ≤ ∑ q ∈ P, P.card * w q := by
    calc
      P.card * (total+1) = ∑ _ ∈ P, (total+1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun q hq => by
        have too := h q hq
        change total < P.card * w q at too
        omega)
  rw [← Finset.mul_sum] at big
  have pos : 0 < P.card := Finset.card_pos.mpr present
  have strict := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self total) pos
  change P.card * (total+1) ≤ P.card * total at big
  omega

/-- Compare squared integers to choose between erasing a clique and keeping
the cheap pivot. Both branches introduce at most 1/sqrt(2) as many errors as
the number of incident errors they clear. -/
theorem repair_choice (c h p i : ℕ) (average : 2*h*p ≤ c^2) :
    2*h^2 ≤ c^2 ∨ 2*p^2 ≤ (c+i)^2 := by
  by_cases erase : 2*h^2 ≤ c^2
  · exact Or.inl erase
  · right
    have low : 2*p^2 ≤ c^2 := by
      by_contra! bad
      have gt : c^2 < 2*h^2 := by omega
      have pos : 0 < 2*h^2 := by omega
      have step₁ := Nat.mul_le_mul_right (c^2) gt.le
      have step₂ := Nat.mul_lt_mul_of_pos_left bad pos
      have sq := Nat.mul_le_mul average average
      nlinarith
    exact low.trans (by nlinarith [Nat.zero_le (c*i)])

/-- Exact integral certificate for the 3+2 sqrt(2) bound. -/
theorem status_polynomial (cleared added gain : ℕ)
    (squared : 2*added^2 ≤ cleared^2) (balance : cleared = added+gain) :
    (cleared+added)^2 + gain^2 ≤ 6 * (cleared+added) * gain := by
  rw [balance] at squared ⊢
  nlinarith

/-- Sharp radical conversion from the ratio guaranteed by the pivot selection. -/
theorem status_bound (cleared added : ℝ) (ha : 0 ≤ cleared) (hb : 0 ≤ added)
    (squared : 2*added^2 ≤ cleared^2) :
    cleared + added ≤ (3 + 2 * Real.sqrt 2) * (cleared - added) := by
  let s : ℝ := Real.sqrt 2
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : (s*added)^2 ≤ cleared^2 := by
    rw [mul_pow, hs]
    exact squared
  have hsa : s*added ≤ cleared := by
    by_contra! bad
    have pos : 0 < s*added + cleared := by linarith
    nlinarith [mul_pos (sub_pos.mpr bad) pos]
  have positive : 0 ≤ (2+2*s)*(cleared-s*added) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hsa)
  have hs' : added*s^2 = added*2 := by rw [hs]
  change cleared + added ≤ (3+2*s)*(cleared-added)
  nlinarith

end CliqueStability

#print axioms CliqueStability.min_mass
#print axioms CliqueStability.repair_choice
#print axioms CliqueStability.status_polynomial
#print axioms CliqueStability.status_bound
