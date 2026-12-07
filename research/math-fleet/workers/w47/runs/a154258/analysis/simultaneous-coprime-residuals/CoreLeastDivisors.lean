module

prelude
public import CoreBoundedSelectedFactors
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core

/-- The smallest divisor greater than one encountered among 1,...,k, with r
as the initial candidate. Only inputs r ≥ 3 are used in the conclusions. -/
def leastDivisorThrough (r : Nat) : Nat → Nat
  | 0 => r
  | k+1 =>
    let old := leastDivisorThrough r k
    if 1 < k+1 ∧ k+1 ∣ r ∧ k+1 < old then k+1 else old

def leastDivisor (r : Nat) := leastDivisorThrough r r

theorem leastDivisorThrough_valid {r : Nat} (hr : 1 < r) (k : Nat) :
    1 < leastDivisorThrough r k ∧ leastDivisorThrough r k ∣ r := by
  induction k with
  | zero => exact ⟨hr, Nat.dvd_refl _⟩
  | succ k ih =>
    rw [leastDivisorThrough]
    split
    · rename_i h
      exact ⟨h.1,h.2.1⟩
    · exact ih

theorem leastDivisorThrough_step (r k : Nat) :
    leastDivisorThrough r (k+1) ≤ leastDivisorThrough r k := by
  rw [leastDivisorThrough]
  split
  · rename_i h
    exact Nat.le_of_lt h.2.2
  · exact Nat.le_refl _

theorem leastDivisorThrough_min {r d : Nat} (big : 1 < d) (dvd : d ∣ r) (k : Nat)
    (bound : d ≤ k) : leastDivisorThrough r k ≤ d := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Classical.em (d ≤ k) with prior | last
    · exact Nat.le_trans (leastDivisorThrough_step _ _) (ih prior)
    · have hd : d=k+1 := by omega
      subst d
      rw [leastDivisorThrough]
      split
      · exact Nat.le_refl _
      · rename_i miss
        exact Nat.le_of_not_gt (fun lt => miss ⟨big,dvd,lt⟩)

theorem leastDivisor_spec {r : Nat} (hr : 1 < r) :
    (1 < leastDivisor r ∧ leastDivisor r ∣ r) ∧
    ∀ d, 1 < d → d ∣ r → leastDivisor r ≤ d := by
  refine ⟨leastDivisorThrough_valid hr r,fun d big dvd => ?_⟩
  exact leastDivisorThrough_min big dvd r (Nat.le_of_dvd (by omega) dvd)

/-- This primality characterization quantifies over every natural divisor. -/
def HasOnlyTrivialDivisors (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

theorem leastDivisor_prime {r : Nat} (hr : 1 < r) :
    HasOnlyTrivialDivisors (leastDivisor r) := by
  obtain ⟨⟨big,dvd⟩,least⟩ := leastDivisor_spec hr
  refine ⟨big,fun d divides => ?_⟩
  have pos := Nat.pos_of_dvd_of_pos divides (show 0 < leastDivisor r by omega)
  rcases Classical.em (d=1) with one | other
  · exact Or.inl one
  · have lower := least d (by omega) (Nat.dvd_trans divides dvd)
    have upper := Nat.le_of_dvd (show 0 < leastDivisor r by omega) divides
    exact Or.inr (by omega)

/-- Fifteen different prime values are furnished by fifteen eligible shifts.
Each value is the *least* positive nontrivial divisor of its own odd residual. -/
theorem fifteen_least_divisors {n B : Nat} (avoid : AvoidsWithin 14 n B) :
    ∃ w : Fin 15 → Nat,
      (∀ i, AllowedIn n B (w i) ∧
        HasOnlyTrivialDivisors (leastDivisor (n-w i)) ∧
        leastDivisor (n-w i) ∣ n-w i ∧
        ∀ d, 1 < d → d ∣ n-w i → leastDivisor (n-w i) ≤ d) ∧
      ∀ i j, leastDivisor (n-w i) = leastDivisor (n-w j) → i=j := by
  have hr {h : Nat} (good : AllowedIn n B h) : 1 < n-h := by
    have size := good.2.2.1
    omega
  obtain ⟨w,good,different⟩ := selected_factors_within avoid
    (fun h => leastDivisor (n-h)) (fun _ a => (leastDivisor_spec (hr a)).1)
  refine ⟨w,fun i => ?_,different⟩
  have size := hr (good i)
  exact ⟨good i,leastDivisor_prime size,(leastDivisor_spec size).1.2,
    (leastDivisor_spec size).2⟩

#print axioms leastDivisor_spec
#print axioms fifteen_least_divisors
end A154258.ResidueCertificate.Core
