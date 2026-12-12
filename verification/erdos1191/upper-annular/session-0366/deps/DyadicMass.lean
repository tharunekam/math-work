module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace Erdos1191.DyadicMass
open Finset

private def bits (n w : ℕ) := ∑ t ∈ range n, if 2^t ≤ w then 2^t else 0

private theorem total (n : ℕ) : (∑ t ∈ range n, (2 : ℕ)^t)+1=2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

private theorem bit_bounds (n w : ℕ) (hw : w < 2^n) : w ≤ bits n w ∧ bits n w ≤ 2*w := by
  induction n generalizing w with
  | zero => simp [bits] at *; omega
  | succ n ih =>
    by_cases high : 2^n ≤ w
    · have full : bits (n+1) w = ∑ t ∈ range (n+1), (2 : ℕ)^t := by
        apply sum_congr rfl
        intro t ht
        have le : t ≤ n := Nat.le_of_lt_succ (mem_range.mp ht)
        rw [if_pos ((Nat.pow_le_pow_right (by decide) le).trans high)]
      have top := total (n+1)
      rw [full]
      rw [pow_succ] at top hw
      omega
    · have under : w < 2^n := by omega
      have equal : bits (n+1) w = bits n w := by simp [bits,sum_range_succ,high]
      rw [equal]
      exact ih w under

private theorem power_sq (k : ℕ) : ((2 : ℕ)^k)^2 = 4^k := by
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
  rfl

private theorem cutoff (k t x : ℕ) (ht : t ≤ k) (hx : 0 < x) :
    2^t ≤ Nat.sqrt (4^k/x) ↔ x ≤ 4^(k-t) := by
  rw [Nat.le_sqrt',Nat.le_div_iff_mul_le hx,power_sq]
  have eq : (4 : ℕ)^k = 4^t * 4^(k-t) := by rw [←pow_add]; congr 1; omega
  rw [eq]
  exact Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide) )

/-- At horizon 4^k a mark contributes its lower powers of two to the scaled
cumulative count. Their sum lies between its integral weight and twice that weight. -/
theorem charge (k x : ℕ) (hx : 0<x) :
    let w := Nat.sqrt (4^k/x)
    let cost := ∑ t ∈ range (k+1), if x≤4^(k-t) then 2^t else 0
    w ≤ cost ∧ cost ≤ 2*w := by
  intro w cost
  have same : cost = bits (k+1) w := by
    apply sum_congr rfl
    intro t ht
    have le : t≤k := Nat.le_of_lt_succ (mem_range.mp ht)
    simp only [cutoff k t x le hx, w]
  have root : w ≤ 2^k := calc
    w ≤ Nat.sqrt (4^k) := Nat.sqrt_le_sqrt (Nat.div_le_self ..)
    _ = 2^k := by rw [←power_sq, Nat.sqrt_eq']
  have next : w < 2^(k+1) := by
    have pos : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    rw [pow_succ]; omega
  rw [same]
  exact bit_bounds _ _ next

/-- The actual finite weight and the cumulative counting function sandwich
one another with a factor of two, without any asymptotic regularity. -/
theorem mass_bounds (E : Finset ℕ) (k : ℕ) (pos : ∀ x ∈ E, 0 < x) :
    let W := ∑ x ∈ E, Nat.sqrt (4^k/x)
    let H := ∑ t ∈ range (k+1), (2:ℕ)^t * (E.filter (fun x => x≤4^(k-t))).card
    W ≤ H ∧ H ≤ 2*W := by
  intro W H
  let row (x : ℕ) := ∑ t ∈ range (k+1), if x≤4^(k-t) then (2:ℕ)^t else 0
  have same : H = ∑ x ∈ E, row x := by
    calc
      H = ∑ t ∈ range (k+1), ∑ x ∈ E, if x≤4^(k-t) then (2:ℕ)^t else 0 := by
        apply sum_congr rfl
        intro t _
        rw [←sum_filter]
        simp [Nat.mul_comm]
      _ = ∑ x ∈ E, row x := sum_comm
  have lower := sum_le_sum (s:=E) (fun x hx => (charge k x (pos x hx)).1)
  have upper := sum_le_sum (s:=E) (fun x hx => (charge k x (pos x hx)).2)
  rw [same]
  change W ≤ _ ∧ (∑ x ∈ E, row x) ≤ 2*(∑ x ∈ E, Nat.sqrt (4^k/x))
  rw [mul_sum]
  exact ⟨lower,upper⟩

end Erdos1191.DyadicMass

#print axioms Erdos1191.DyadicMass.charge
#print axioms Erdos1191.DyadicMass.mass_bounds
