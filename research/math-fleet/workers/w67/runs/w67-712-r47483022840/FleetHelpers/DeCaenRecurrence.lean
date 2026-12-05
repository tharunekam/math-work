import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

namespace FleetHelpers.DeCaenRecurrence

/-- Iterating the clique deficit inequality produces precisely the binomial
coefficient: each step multiplies by s/(s-a). -/
theorem iterate (a : ℕ) (y : ℕ → ℝ) : ∀ t : ℕ, a ≤ t →
    (∀ s, a < s → s ≤ t → ((s-a : ℕ) : ℝ)*y s ≤ (s : ℝ)*y (s-1)) →
    y t ≤ (t.choose a : ℝ)*y a := by
  intro t
  induction t with
  | zero =>
    intro ha _
    have h : a = 0 := by omega
    subst a
    simp
  | succ j ih =>
    intro ha step
    by_cases eq : a = j+1
    · subst a
      simp
    have haj : a ≤ j := by omega
    have prev := ih haj (fun s hs hu => step s hs (by omega))
    have denom : 0 < ((j+1-a : ℕ) : ℝ) := by exact_mod_cast (show 0 < j+1-a by omega)
    have coeff : (j.choose a : ℝ)*((j+1 : ℕ) : ℝ) =
        ((j+1).choose a : ℝ)*((j+1-a : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_mul_succ_eq j a
    apply le_of_mul_le_mul_left _ denom
    calc
      _ ≤ ((j+1 : ℕ) : ℝ)*y j := by simpa only [Nat.add_sub_cancel] using step (j+1) (by omega) le_rfl
      _ ≤ ((j+1 : ℕ) : ℝ)*((j.choose a : ℝ)*y a) :=
        mul_le_mul_of_nonneg_left prev (by positivity)
      _ = ((j.choose a : ℝ)*((j+1 : ℕ) : ℝ))*y a := by ring
      _ = _ := by rw [coeff]; ring

/-- At the largest clique order the extension count vanishes. Replacing that
order by k-1 makes the resulting universal finite inequality weaker. -/
theorem bound_at_last {n k a t : ℕ} (y : ℕ → ℝ) (low : a ≤ t) (top : t < k)
    (nonneg : 0 ≤ y a) (last : y t = ((n-t : ℕ) : ℝ))
    (step : ∀ s, a < s → s ≤ t → ((s-a : ℕ) : ℝ)*y s ≤ (s : ℝ)*y (s-1)) :
    ((n+1-k : ℕ) : ℝ) ≤ ((k-1).choose a : ℝ)*y a := by
  calc
    _ ≤ ((n-t : ℕ) : ℝ) := by exact_mod_cast (show n+1-k ≤ n-t by omega)
    _ = y t := last.symm
    _ ≤ (t.choose a : ℝ)*y a := iterate a y t low step
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.choose_le_choose a (show t ≤ k-1 by omega)) nonneg

/-- The first deficit, with a=r-1, is exactly the missing-edge proportion
times its number of potentially extending vertices. -/
theorem first_deficit (n a e : ℕ) (hn : a < n) :
    ((n-a : ℕ) : ℝ) - ((a+1 : ℕ) : ℝ)*(e : ℝ)/(n.choose a : ℝ) =
      ((n-a : ℕ) : ℝ)*(1-(e : ℝ)/(n.choose (a+1) : ℝ)) := by
  have leftPos : (0 : ℝ) < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos hn.le
  have rightPos : (0 : ℝ) < (n.choose (a+1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have coeff : (n.choose (a+1) : ℝ)*((a+1 : ℕ) : ℝ) =
      (n.choose a : ℝ)*((n-a : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n a
  have fractions : ((a+1 : ℕ) : ℝ)/(n.choose a : ℝ) =
      ((n-a : ℕ) : ℝ)/(n.choose (a+1) : ℝ) :=
    (div_eq_div_iff leftPos.ne' rightPos.ne').mpr (by linarith [coeff])
  calc
    _ = ((n-a : ℕ) : ℝ) - (((a+1 : ℕ) : ℝ)/(n.choose a : ℝ))*(e : ℝ) := by ring
    _ = _ := by rw [fractions]; ring

/-- De Caen's finite covering inequality after substituting the first and
last deficits. The step assumes only clique sizes through the last actual clique. -/
theorem finite {n k a t e : ℕ} (y : ℕ → ℝ) (hn : a < n) (he : e ≤ n.choose (a+1))
    (low : a ≤ t) (top : t < k) (last : y t = ((n-t : ℕ) : ℝ))
    (first : y a = ((n-a : ℕ) : ℝ) - ((a+1 : ℕ) : ℝ)*(e : ℝ)/(n.choose a : ℝ))
    (step : ∀ s, a < s → s ≤ t → ((s-a : ℕ) : ℝ)*y s ≤ (s : ℝ)*y (s-1)) :
    ((n+1-k : ℕ) : ℝ) ≤ ((k-1).choose a : ℝ)*((n-a : ℕ) : ℝ)*
      (1-(e : ℝ)/(n.choose (a+1) : ℝ)) := by
  rw [first_deficit n a e hn] at first
  have pos : (0 : ℝ) < (n.choose (a+1) : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have he' : (e : ℝ)/(n.choose (a+1) : ℝ) ≤ 1 :=
    (div_le_one pos).mpr (by exact_mod_cast he)
  have nonneg : 0 ≤ y a := by
    rw [first]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr he')
  simpa only [first,mul_assoc] using bound_at_last y low top nonneg last step

end FleetHelpers.DeCaenRecurrence
