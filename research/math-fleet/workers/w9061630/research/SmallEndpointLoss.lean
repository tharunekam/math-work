import PrimeBlockInjection

/-! A finite alternative to lower bounds on the number of small primes. At most
`L` prime endpoints have fewer than `L` available positions in the odd-prime
enumeration. If all length budgets are at most `L`, deleting these endpoints
costs at most `L²` candidate blocks. -/

namespace Erdos358PrimeBlocks

open Finset

theorem sum_div_le_card_add_sq (S : Finset ℕ) (x L : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hpx : ∀ p ∈ S, p ≤ x)
    (hbudget : ∀ p ∈ S, (x-1)/p ≤ L) :
    (∑ p ∈ S, (x-1)/p) ≤ (blocks x).card + L^2 := by
  classical
  let good := S.filter fun p => L ≤ Nat.primeCounting' p
  let bad := S.filter fun p => ¬ L ≤ Nat.primeCounting' p
  have hb : bad.card ≤ L := by
    calc
      bad.card ≤ (range L).card := by
        apply card_le_card_of_injOn Nat.primeCounting'
        · intro p hp
          exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
        · intro p hp q hq e
          calc
            p = Nat.nth Nat.Prime (Nat.primeCounting' p) :=
              (Nat.nth_count (hprime p (mem_filter.mp hp).1)).symm
            _ = Nat.nth Nat.Prime (Nat.primeCounting' q) := congrArg (Nat.nth Nat.Prime) e
            _ = q := Nat.nth_count (hprime q (mem_filter.mp hq).1)
      _ = L := card_range _
  have small : (∑ p ∈ bad, (x-1)/p) ≤ L^2 := calc
    _ ≤ ∑ _p ∈ bad, L := sum_le_sum fun p hp => hbudget p (mem_filter.mp hp).1
    _ = bad.card * L := by simp
    _ ≤ L*L := Nat.mul_le_mul_right L hb
    _ = L^2 := (sq L).symm
  have large : (∑ p ∈ good, (x-1)/p) ≤ (blocks x).card :=
    sum_div_le_card good x (fun p hp => hprime p (mem_filter.mp hp).1)
      (fun p hp => hpx p (mem_filter.mp hp).1)
      (fun p hp => (hbudget p (mem_filter.mp hp).1).trans (mem_filter.mp hp).2)
  have partition : (∑ p ∈ good, (x-1)/p) + (∑ p ∈ bad, (x-1)/p) =
      ∑ p ∈ S, (x-1)/p :=
    sum_filter_add_sum_filter_not S (fun p => L ≤ Nat.primeCounting' p) (fun p => (x-1)/p)
  omega

/-- The logarithmic mass pays once for rounding each prime and once for the
scarcity of possible short endpoints. -/
theorem half_of_reciprocal_mass (S : Finset ℕ) (x L : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hpx : ∀ p ∈ S, p ≤ x)
    (hbudget : ∀ p ∈ S, (x-1)/p ≤ L) (hcost : 50*(S.card + L^2) ≤ x)
    (hfloor : ∀ p ∈ S, (x:ℝ) * (p:ℝ)⁻¹ ≤ (((x-1)/p:ℕ):ℝ) + 1)
    (hmass : (13:ℝ)/25 ≤ ∑ p ∈ S, (p:ℝ)⁻¹) :
    x ≤ 2*(blocks x).card := by
  have hcNat := sum_div_le_card_add_sq S x L hprime hpx hbudget
  have hc : ((∑ p ∈ S, (x-1)/p : ℕ):ℝ) ≤ ((blocks x).card:ℝ) + ((L^2:ℕ):ℝ) := by
    exact_mod_cast hcNat
  have hcost' : 50*((S.card:ℝ) + ((L^2:ℕ):ℝ)) ≤ (x:ℝ) := by exact_mod_cast hcost
  have hs : (x:ℝ) * (∑ p ∈ S, (p:ℝ)⁻¹) ≤ ((∑ p ∈ S, (x-1)/p : ℕ):ℝ) + S.card := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ S, ((((x-1)/p : ℕ):ℝ)+1) := Finset.sum_le_sum hfloor
      _ = _ := by simp [Finset.sum_add_distrib]
  have hr := mul_le_mul_of_nonneg_left hmass (show (0:ℝ) ≤ x by positivity)
  have h : (x:ℝ) ≤ 2*((blocks x).card:ℝ) := by linarith only [hc,hcost',hs,hr]
  exact_mod_cast h

/-- On the hundredth-power window the rounding cost and small-endpoint loss
together are at most one fiftieth of the target cutoff. -/
theorem window_cost {n x : ℕ} (S : Finset ℕ) (hn : 100 ≤ n) (hx : n^100 ≤ x)
    (hmem : ∀ p ∈ S, 0<p ∧ p≤n^99) : 50*(S.card + (n^49)^2) ≤ x := by
  have hsub : S ⊆ Icc 1 (n^99) := fun p hp => mem_Icc.mpr (hmem p hp)
  have hcard : S.card ≤ n^99 := by simpa using card_le_card hsub
  have he : (n^49)^2 = n^98 := by ring
  have hpow : n^98 ≤ n^99 := Nat.pow_le_pow_right (by omega) (by decide)
  have hab : S.card+(n^49)^2 ≤ 2*n^99 := by omega
  calc
    50*(S.card+(n^49)^2) ≤ 50*(2*n^99) := Nat.mul_le_mul_left 50 hab
    _ = 100*n^99 := by ring
    _ ≤ n*n^99 := Nat.mul_le_mul_right _ hn
    _ = n^100 := by ring
    _ ≤ x := hx

end Erdos358PrimeBlocks
