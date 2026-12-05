import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime

namespace A154258.PolynomialCurve

/-- A periodic shift with fewer parameter classes than its modulus omits a residue. -/
theorem missing_residue {p period : Nat} (pos : 0 < period) (small : period < p)
    (h : Nat → Nat) (periodic : ∀ i, h i % p = h (i % period) % p) :
    ∃ r < p, ∀ i, h i % p ≠ r := by
  classical
  let values := (Finset.range period).image (fun i => h i % p)
  have bound : values.card ≤ period := by
    simpa [values] using
      (Finset.card_image_le (s := Finset.range period) (f := fun i => h i % p))
  by_contra! all_hit
  have covered : Finset.range p ⊆ values := by
    intro r hr
    obtain ⟨i, hi⟩ := all_hit r (Finset.mem_range.mp hr)
    exact Finset.mem_image.mpr ⟨i % period, Finset.mem_range.mpr (Nat.mod_lt _ pos),
      (periodic i).symm.trans hi⟩
  have full := Finset.card_le_card covered
  rw [Finset.card_range] at full
  omega

/-- Thinning the index parameter preserves a nonlinear prescribed index relation. -/
theorem joint_period_hole {p period : Nat} (pos : 0 < period) (small : period < p)
    (s t : Nat → Nat)
    (hs : ∀ i, Nat.fib (s i) % p = Nat.fib (s (i % period)) % p)
    (ht : ∀ i, Nat.fib (t i) % p = Nat.fib (t (i % period)) % p) :
    ∃ r < p, ∀ i, (Nat.fib (s i) + Nat.fib (t i)^2) % p ≠ r := by
  apply missing_residue pos small (fun i => Nat.fib (s i) + Nat.fib (t i)^2)
  intro i
  exact Nat.ModEq.add (hs i) (Nat.ModEq.pow 2 (ht i))

def parabolaShift (j : Nat) : Nat := Nat.fib j + Nat.fib (j^2+1)^2

/-- The three unthinned candidate primes at indices 2,4,5 have a mod-three obstruction. -/
theorem raw_three_obstructed (n : Nat) (big : parabolaShift 5 + 3 < n) :
    ¬ ((n-parabolaShift 2).Prime ∧ (n-parabolaShift 4).Prime ∧ (n-parabolaShift 5).Prime) := by
  have v2 : parabolaShift 2 = 26 := by decide +kernel
  have v4 : parabolaShift 4 = 2550412 := by decide +kernel
  have v5 : parabolaShift 5 = 14736260454 := by decide +kernel
  rw [v5] at big
  rw [v2,v4,v5]
  rintro ⟨pa,pb,pc⟩
  have reject (m : Nat) (hp : m.Prime) (large : 3<m) : ¬ 3 ∣ m := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have a := reject _ pa (by omega)
  have b := reject _ pb (by omega)
  have c := reject _ pc (by omega)
  omega

theorem first_curve_pair :
    (2550429 - parabolaShift 2).Prime ∧ (2550429 - parabolaShift 4).Prime ∧
    Odd (Nat.fib 2) ∧ Odd (Nat.fib 4) := by
  have a : 2550429 - parabolaShift 2 = 2550403 := by decide +kernel
  have b : 2550429 - parabolaShift 4 = 17 := by decide +kernel
  rw [a,b]
  exact ⟨by norm_num, by norm_num, by decide +kernel, by decide +kernel⟩

end A154258.PolynomialCurve

#print axioms A154258.PolynomialCurve.missing_residue
#print axioms A154258.PolynomialCurve.joint_period_hole
#print axioms A154258.PolynomialCurve.raw_three_obstructed
#print axioms A154258.PolynomialCurve.first_curve_pair
