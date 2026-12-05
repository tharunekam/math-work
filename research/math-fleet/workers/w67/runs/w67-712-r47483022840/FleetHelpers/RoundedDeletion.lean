import FleetHelpers.SmallOrderDensity
import FleetHelpers.Deletion

/-! Iterating the integral deletion bound sharpens each known finite upper bound. -/

namespace FleetHelpers.RoundedDeletion

open FleetHelpers.Erdos712

/-- Start at order m with an upper bound u, and round down once at each new vertex. -/
def bound (m r u : ℕ) : ℕ → ℕ
  | 0 => u
  | j+1 => (m+j+1) * bound m r u j / (m+j+1-r)

theorem bound_spec {m r k u : ℕ} (hr : r ≤ m)
    (hu : Hypergraph.cliqueExtremalNumber m r k ≤ u) (j : ℕ) :
    Hypergraph.cliqueExtremalNumber (m+j) r k ≤ bound m r u j := by
  induction j with
  | zero => exact hu
  | succ j ih =>
    have hmn : r ≤ m+j := by omega
    have hpos : 0 < m+j+1-r := by omega
    change Hypergraph.cliqueExtremalNumber (m+j+1) r k ≤ (m+j+1) * bound m r u j / (m+j+1-r)
    exact (Nat.le_div_iff_mul_le hpos).2
      ((FleetHelpers.Deletion.deletion_count (m+j) r k hmn).trans (Nat.mul_le_mul_left _ ih))

theorem density_le_rounded {m r k u : ℕ} {d : ℝ} (hr : r ≤ m)
    (hu : Hypergraph.cliqueExtremalNumber m r k ≤ u) (hd : HasDensity k r d) (j : ℕ) :
    d ≤ (bound m r u j : ℝ) / (m+j).choose r := by
  calc
    d ≤ edgeDensity (m+j) k r := density_le_finite (by omega) hd
    _ ≤ _ := by
      unfold edgeDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast bound_spec hr hu j)
        (Nat.cast_nonneg _)

private theorem choose64 : Nat.choose 64 3 = 41664 := by decide +kernel

theorem density_le_from_nine {d : ℝ} (hd : HasDensity 4 3 d) : d ≤ 233/372 := by
  have h := density_le_rounded (by decide : 3 ≤ 9)
    FleetHelpers.SmallOrders.extremal_nine.le hd 55
  have c : bound 9 3 54 55 = 26096 := by decide +kernel
  rw [c, show 9+55=64 by rfl, choose64] at h
  norm_num at h ⊢
  exact h

theorem density_le_from_ten {d : ℝ} (hu : Hypergraph.cliqueExtremalNumber 10 3 4 ≤ 75)
    (hd : HasDensity 4 3 d) : d ≤ 2133/3472 := by
  have h := density_le_rounded (by decide : 3 ≤ 10) hu hd 54
  have c : bound 10 3 75 54 = 25596 := by decide +kernel
  rw [c, show 10+54=64 by rfl, choose64] at h
  norm_num at h ⊢
  exact h

theorem tetrahedron_interval_from_nine :
    ∃ d ∈ Set.Icc (5/9 : ℝ) (233/372), HasDensity 4 3 d := by
  obtain ⟨d,hd⟩ := exists_density 4 3
  exact ⟨d, ⟨FleetHelpers.Tripartite.five_ninths_le_limit hd, density_le_from_nine hd⟩, hd⟩

end FleetHelpers.RoundedDeletion
