prelude
import BinaryGraphCaps
import BinaryCapacity

namespace Erdos77BinaryScale

open Erdos77Binary

/-- At each diagonal order the actual loopless coloring meets both native
degree caps and every mixed codegree cap offered by the predecessor array. -/
theorem local_graph_at_each_scale (k : Nat) (hk : 5 ≤ k) :
    let m := exponent k
    mass m (fun u => u ≠ origin m) = (cap k k:Int)-1 ∧
      (∀ u : Cube m, u ≠ origin m → ∀ s : Bool,
        mass m (Edge m s u) ≤ (cap (k-1) k:Int)-1) ∧
      (∀ u v : Cube m, u ≠ origin m → v ≠ origin m → u ≠ v → ∀ s t : Bool,
        mass m (fun x => Edge m s u x ∧ Edge m t v x) ≤ (cap (k-2) k:Int)-1) := by
  have hm := diagonal_capacity_margins k hk
  have hc : (2:Int)^(exponent k) = (size k:Int) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [vertices, cap_diagonal (by omega), hc]
  · intro u hu s
    have deg := graph_degree (exponent k) u hu s
    rw [hc] at deg
    omega
  · intro u v hu hv huv s t
    have co := graph_codegree (exponent k) u v hu hv huv s t
    rw [hc] at co
    omega

/-- At the lower subsequence, doubling creates an exponential excess over squaring. -/
theorem doubling_excess (j : Nat) :
    size (12*4^j) = size (6*4^j)^2 * 2^(4^j) := by
  rw [size_upper_scale, size_lower_scale, ←Nat.pow_mul, ←Nat.pow_add]
  congr 1
  omega

/-- At the next factor-two scale the excess reverses to an exponential shortfall. -/
theorem doubling_shortfall (j : Nat) :
    size (24*4^j) * 2^(2*4^j) = size (12*4^j)^2 := by
  have idx : 24*4^j = 6*4^(j+1) := by rw [Nat.pow_succ]; omega
  rw [idx, size_lower_scale, size_upper_scale, Nat.pow_succ 4 j, ←Nat.pow_add, ←Nat.pow_mul]
  congr 1
  omega

/-- The exact two consecutive failures of approximate squaring occur arbitrarily far out. -/
theorem arbitrary_two_scale_defect (K : Nat) :
    ∃ n : Nat, K ≤ n ∧ 0 < n ∧
      size (2*n) = size n^2 * 2^(n/6) ∧
      size (4*n) * 2^(2*(n/6)) = size (2*n)^2 := by
  have grows (j : Nat) : j+1 ≤ 4^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ]; omega
  have g := grows K
  refine ⟨6*4^K, by omega, by omega, ?_, ?_⟩
  · rw [show 2*(6*4^K)=12*4^K by omega, show 6*4^K/6=4^K by omega]
    exact doubling_excess K
  · rw [show 4*(6*4^K)=24*4^K by omega, show 2*(6*4^K)=12*4^K by omega,
      show 6*4^K/6=4^K by omega]
    exact doubling_shortfall K

end Erdos77BinaryScale

#print axioms Erdos77BinaryScale.local_graph_at_each_scale
#print axioms Erdos77BinaryScale.doubling_excess
#print axioms Erdos77BinaryScale.doubling_shortfall
#print axioms Erdos77BinaryScale.arbitrary_two_scale_defect
