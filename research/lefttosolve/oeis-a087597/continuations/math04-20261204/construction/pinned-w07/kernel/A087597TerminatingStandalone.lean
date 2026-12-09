import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Standalone research helper. It repeats the exact registered digit definition
by @unserus to permit independent elaboration with minimal Mathlib imports. -/

namespace A087597StandaloneDefinition

def a040115 (n : ℕ) : ℕ :=
  let l := Nat.digits 10 n
  Nat.ofDigits 10 (List.zipWith (fun a b => Int.natAbs ((a : ℤ) - b)) l l.tail)

end A087597StandaloneDefinition


/-!
Research helper for the terminating decimal endpoint obstruction in A087597.
The adjacent-digit difference function is the registered definition by @unserus.
-/

namespace A087597TerminatingHelper

open A087597StandaloneDefinition

theorem digitDifference_ten_mul {n : ℕ} (hn : 0 < n) :
    a040115 (10 * n) = n % 10 + 10 * a040115 n := by
  unfold a040115
  rw [Nat.digits_base_mul (b := 10) (by decide) hn,
      Nat.digits_eq_cons_digits_div (b := 10) (by decide) hn.ne']
  simp [Nat.ofDigits_cons]
  rfl

theorem digitDifference_hundred_mul {n : ℕ} (hn : 0 < n) :
    a040115 (100 * n) = 10 * (n % 10) + 100 * a040115 n := by
  have hten : 0 < 10 * n := by positivity
  have hmod : (10 * n) % 10 = 0 := by omega
  calc
    a040115 (100 * n) = a040115 (10 * (10 * n)) := by congr 1; ring
    _ = 10 * (n % 10) + 100 * a040115 n := by
      rw [digitDifference_ten_mul hten, digitDifference_ten_mul hn, hmod]
      ring

theorem digitDifference_hundred_mul_of_ten_dvd {n : ℕ} (hn : 0 < n) (h : 10 ∣ n) :
    a040115 (100 * n) = 100 * a040115 n := by
  rw [digitDifference_hundred_mul hn, Nat.mod_eq_zero_of_dvd h]
  simp

private theorem square_mod_four (v : ℕ) :
    ∃ s : ℕ, v ^ 2 = 4 * s ∨ v ^ 2 = 4 * s + 1 := by
  by_cases h : v % 2 = 0
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, v = 2 * t := ⟨v / 2, by omega⟩
    exact ⟨t^2, Or.inl (by rw [ht]; ring)⟩
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, v = 2 * t + 1 := ⟨v / 2, by omega⟩
    exact ⟨t^2+t, Or.inr (by rw [ht]; ring)⟩

theorem digitDifference_twenty_square_ne_five_square (c : ℕ) :
    0 < c → ∀ v : ℕ, a040115 (20 * c^2) ≠ 5 * v^2 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hc v heq
    have hprime : Nat.Prime 5 := by decide
    have hdec : a040115 (20 * c^2) = (2 * c^2) % 10 + 10 * a040115 (2 * c^2) := by
      calc
        a040115 (20 * c^2) = a040115 (10 * (2 * c^2)) := by congr 1; ring
        _ = _ := digitDifference_ten_mul (by positivity)
    have hdiv : 5 ∣ 2 * c^2 := by omega
    have hfive : 5 ∣ c := hprime.dvd_of_dvd_pow
      ((hprime.dvd_mul.mp hdiv).resolve_left (by decide))
    by_cases hten : 10 ∣ c
    · obtain ⟨u, hcu⟩ := hten
      have hu : 0 < u := by omega
      have hlt : u < c := by omega
      have hscale : a040115 (20 * c^2) = 100 * a040115 (20 * u^2) := by
        calc
          a040115 (20 * c^2) = a040115 (100 * (20 * u^2)) := by
            rw [hcu]
            congr 1; ring
          _ = 100 * a040115 (20 * u^2) :=
            digitDifference_hundred_mul_of_ten_dvd (n := 20 * u^2) (by positivity) (by omega)
      have hv5 : 5 ∣ v := hprime.dvd_of_dvd_pow (show 5 ∣ v^2 by omega)
      have hv2 : 2 ∣ v := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ v^2 by omega)
      obtain ⟨w, hvw⟩ : 10 ∣ v := by omega
      have hvsq : v^2 = 100 * w^2 := by rw [hvw]; ring
      exact ih u hlt hu w (by omega)
    · obtain ⟨u, hcu⟩ := hfive
      obtain ⟨t, hut⟩ : ∃ t : ℕ, u = 2 * t + 1 := ⟨u / 2, by omega⟩
      have hu_sq : u^2 = 2 * (2 * t^2 + 2 * t) + 1 := by rw [hut]; ring
      have hmod : (5 * u^2) % 10 = 5 := by omega
      have hend : a040115 (20 * c^2) = 50 + 100 * a040115 (5 * u^2) := by
        calc
          a040115 (20 * c^2) = a040115 (100 * (5 * u^2)) := by
            rw [hcu]
            congr 1; ring
          _ = 50 + 100 * a040115 (5 * u^2) := by
            have hpos : 0 < u := by omega
            rw [digitDifference_hundred_mul (n := 5 * u^2) (by positivity), hmod]
      obtain ⟨s, hs | hs⟩ := square_mod_four v <;> omega

end A087597TerminatingHelper

example : ∀ c : ℕ, 0 < c → ∀ v : ℕ,
    _root_.A087597StandaloneDefinition.a040115 (20 * c^2) ≠ 5 * v^2 :=
  _root_.A087597TerminatingHelper.digitDifference_twenty_square_ne_five_square

#print axioms A087597TerminatingHelper.digitDifference_twenty_square_ne_five_square
