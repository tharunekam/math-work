import FleetHelpers.UniformityLift
import FleetHelpers.Deletion
import FleetHelpers.Density

namespace FleetHelpers.UniformityLift

open Filter FleetHelpers.Erdos712

/-- Raising the uniformity and forbidden clique size together preserves at
least the old normalized edge count. -/
theorem finite_comparison (n : ℕ) {r k : ℕ} (hrk : r ≤ k) :
    (n-r) * Hypergraph.cliqueExtremalNumber n r k ≤
      (r+1) * Hypergraph.cliqueExtremalNumber n (r+1) (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hrn : r ≤ n
    · let A (i : ℕ) := Hypergraph.cliqueExtremalNumber i r k
      let B (i : ℕ) := Hypergraph.cliqueExtremalNumber i (r+1) (k+1)
      change (n+1-r)*A (n+1) ≤ (r+1)*B (n+1)
      calc
        (n+1-r)*A (n+1) = A (n+1)*(n+1-r) := Nat.mul_comm _ _
        _ ≤ (n+1)*A n := Deletion.deletion_count n r k hrn
        _ = (n-r)*A n + (r+1)*A n := by
          rw [← Nat.add_mul,show n-r+(r+1) = n+1 by omega]
        _ ≤ (r+1)*B n + (r+1)*A n := Nat.add_le_add_right ih _
        _ = (r+1)*(B n+A n) := (Nat.mul_add _ _ _).symm
        _ ≤ (r+1)*B (n+1) := Nat.mul_le_mul_left _ (extremal_succ n hrk)
    · simp only [show n+1-r = 0 by omega,Nat.zero_mul,Nat.zero_le]

theorem normalized_comparison {n r k : ℕ} (hrk : r ≤ k) (hrn : r+1 ≤ n) :
    edgeDensity n k r ≤ edgeDensity n (k+1) (r+1) := by
  let A := Hypergraph.cliqueExtremalNumber n r k
  let B := Hypergraph.cliqueExtremalNumber n (r+1) (k+1)
  have enlarged : A*n.choose (r+1)*(r+1) ≤ B*n.choose r*(r+1) := calc
    A*n.choose (r+1)*(r+1) = A*(n.choose (r+1)*(r+1)) := Nat.mul_assoc _ _ _
    _ = A*(n.choose r*(n-r)) := by rw [Nat.choose_succ_right_eq]
    _ = ((n-r)*A)*n.choose r := by ac_rfl
    _ ≤ ((r+1)*B)*n.choose r := Nat.mul_le_mul_right _ (finite_comparison n hrk)
    _ = B*n.choose r*(r+1) := by ac_rfl
  change (A : ℝ)/(n.choose r : ℝ) ≤ (B : ℝ)/(n.choose (r+1) : ℝ)
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (show r ≤ n by omega))
    (by exact_mod_cast Nat.choose_pos hrn)]
  exact_mod_cast Nat.le_of_mul_le_mul_right enlarged (Nat.zero_lt_succ r)

theorem normalized_iterate {n r k : ℕ} (t : ℕ) (hrk : r ≤ k) (hn : r+t ≤ n) :
    edgeDensity n k r ≤ edgeDensity n (k+t) (r+t) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    exact (ih (by omega)).trans (normalized_comparison (by omega : r+t ≤ k+t) hn)

/-- For any number of diagonal steps, compare the actual two registered
limits directly, without selecting intermediate limiting densities. -/
theorem density_iterate {r k : ℕ} (t : ℕ) {d e : ℝ} (hrk : r ≤ k)
    (hd : HasDensity k r d) (he : HasDensity (k+t) (r+t) e) : d ≤ e := by
  apply le_of_tendsto_of_tendsto hd he
  filter_upwards [eventually_ge_atTop (r+t)] with n hn
  exact normalized_iterate t hrk hn

#print axioms normalized_comparison
#print axioms density_iterate
end FleetHelpers.UniformityLift
