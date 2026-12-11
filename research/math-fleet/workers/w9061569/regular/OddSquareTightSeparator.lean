import Mathlib

namespace Erdos552

open scoped BigOperators

/-- The nonzero Y rows contribute exactly twice the high degree to the
rectangular incidence column. -/
theorem odd_tight_column_sum {H M : Type*} [Fintype H] [Fintype M]
    (Y : H → M → ℤ) (x : H → ℤ)
    (hY : ∀ h, x h * (∑ b, Y h b) = 2*x h) :
    (∑ b, ∑ h, Y h b*x h) = 2*(∑ h, x h) := by
  calc
    _ = ∑ h, ∑ b, Y h b*x h := by rw [Finset.sum_comm]
    _ = ∑ h, x h*(∑ b, Y h b) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_mul, mul_comm]
    _ = ∑ h, 2*x h := by simp_rw [hY]
    _ = _ := by rw [Finset.mul_sum]

/-- Every forbidden column has at most one incidence per eligible label. -/
theorem odd_tight_column_capacity {ι : Type*}
    (eligible : Finset ι) (z : ι → ℤ) (a d k j : ℤ)
    (hsum : (∑ i ∈ eligible, z i) = 2*d)
    (hupper : ∀ i ∈ eligible, z i ≤ 1)
    (hcard : (eligible.card : ℤ) = 2*a-k+j)
    (hd : a ≤ d) :
    k ≤ j := by
  classical
  have hle : (∑ i ∈ eligible, z i) ≤ (∑ _i ∈ eligible, (1 : ℤ)) :=
    Finset.sum_le_sum (fun i hi => hupper i hi)
  have hcount : (∑ _i ∈ eligible, (1 : ℤ)) = (eligible.card : ℤ) := by simp
  omega

/-- The exact forbidden-edge capacity excludes too few incident separator labels. -/
theorem odd_tight_forbidden_edge_capacity (a d k j : ℤ)
    (hd : a ≤ d) (h : 2*d ≤ 2*a-k+j) :
    k ≤ j := by omega

/-- An internal edge in a two-label tight separator forces equal odd components. -/
theorem odd_tight_two_label_internal (a d u v : ℤ)
    (hd : a ≤ d) (hu : d ≤ u) (hv : d ≤ v)
    (ht : u+v = 2*a) (hp : u%2=1) :
    u=a ∧ v=a ∧ d=a ∧ a%2=1 := by omega

end Erdos552

#print axioms Erdos552.odd_tight_column_sum
#print axioms Erdos552.odd_tight_column_capacity
#print axioms Erdos552.odd_tight_forbidden_edge_capacity
#print axioms Erdos552.odd_tight_two_label_internal
