import GridDP

/-! Executable integer checks for the direct gaps in the two-subset top group. -/

namespace MO121687.TopBox

open MO121687.TopOrder MO121687.GridDP
open scoped BigOperators

/-- The factorial implementation avoids expanding Pascal recursion in the kernel. -/
def binom (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial*(n-k).factorial) else 0

theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  by_cases hk : k ≤ n
  · simp [binom, hk, Nat.choose_eq_factorial_div_factorial hk]
  · simp [binom, hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Denominator-cleared degree-d gain for one top-group count pair.
For d ≥ 2 the natural subtraction at L < 3 agrees with the zero convention. -/
def gap (g d u v : ℕ) : ℤ :=
  let L := 2*u+v
  (((g-1)^d*g^2*binom L d : ℕ) : ℤ) -
    ((g^d*((g-u)*(g-v)*binom L d + u*(g-v)*binom (L-2) d +
      (g-u)*v*binom (L-1) d + u*v*binom (L-3) d) : ℕ) : ℤ)

def weight (a : Array ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

def signedGap (g d : ℕ) (us vs : Array ℕ) (i j : ℕ) : ℤ :=
  (weight us i : ℤ) * weight vs j * gap g d i j

/-- Test a single signed grid, using pointwise positivity when available. -/
def certGrid (a b : ℕ) (w : Grid) : Bool :=
  decide (∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, 0 ≤ w i j) || check a b w

theorem upperMass_of_certGrid {a b : ℕ} {w : Grid} (h : certGrid a b w = true) :
    UpperMass (Finset.range a ×ˢ Finset.range b) (fun z => (w z.1 z.2 : ℚ)) := by
  rcases Bool.or_eq_true_iff.mp h with hw | hc
  · have hpos : ∀ i ∈ Finset.range a, ∀ j ∈ Finset.range b, 0 ≤ w i j := of_decide_eq_true hw
    intro t hts _
    apply Finset.sum_nonneg
    intro z hz
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (hts hz)
    exact_mod_cast hpos z.1 hi z.2 hj
  · exact upperMass_rat_of_check hc

/-- One reference pair, checked simultaneously in every active gap degree. -/
def checkRef (g : ℕ) (us vs : Array ℕ) : Bool :=
  (List.range (3*g-1)).all (fun k =>
    certGrid (g+1) (g+1) (signedGap g (k+2) us vs))

theorem upperMass_of_checkRef {g d : ℕ} {us vs : Array ℕ} (hd : 2 ≤ d) (hdeg : d ≤ 3*g)
    (h : checkRef g us vs = true) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => (signedGap g d us vs z.1 z.2 : ℚ)) := by
  have hk : d-2 ∈ List.range (3*g-1) := List.mem_range.mpr (by omega)
  have hs := List.all_eq_true.mp h (d-2) hk
  rw [Nat.sub_add_cancel hd] at hs
  exact upperMass_of_certGrid hs

/-- Full likelihood transport from a checked integer reference. -/
theorem upperMass_of_reference {g d : ℕ} {us vs : Array ℕ} {U V : ℕ → ℚ}
    (hd : 2 ≤ d) (hdeg : d ≤ 3*g) (h : checkRef g us vs = true)
    (hu : ∀ i ∈ Finset.range (g+1), 0 < (weight us i : ℚ))
    (hv : ∀ j ∈ Finset.range (g+1), 0 < (weight vs j : ℚ))
    (hU : ∀ i ∈ Finset.range (g+1), 0 ≤ U i)
    (hV : ∀ j ∈ Finset.range (g+1), 0 ≤ V j)
    (hxu : MonotoneOn (fun i => U i / (weight us i : ℚ)) (↑(Finset.range (g+1)) : Set ℕ))
    (hxv : MonotoneOn (fun j => V j / (weight vs j : ℚ)) (↑(Finset.range (g+1)) : Set ℕ)) :
    UpperMass (Finset.range (g+1) ×ˢ Finset.range (g+1))
      (fun z => U z.1 * V z.2 * (gap g d z.1 z.2 : ℚ)) := by
  apply upperMass_product_reweight hu hv hU hV hxu hxv
  simpa only [signedGap, Int.cast_mul, Int.cast_natCast] using upperMass_of_checkRef hd hdeg h

/-- The N = 229 universal g = 2 reference marginals, with all five gap degrees checked. -/
theorem checkRef_two : checkRef 2 #[13225,26220,12882] #[3505683,1405300,137150] = true := by
  decide +kernel

end MO121687.TopBox
