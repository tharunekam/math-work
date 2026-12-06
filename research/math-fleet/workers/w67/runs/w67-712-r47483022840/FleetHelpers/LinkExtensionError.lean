import FleetHelpers.LinkExtensionDensity
import FleetHelpers.MissingDensity

namespace FleetHelpers.LinkExtension

open FleetHelpers.Erdos712

/-- A lower rank density can replace its exact finite count in the paired-colour correction. -/
theorem two_density_bound {m r k : ℕ} (hr : 4≤r) (hk : r≤k) (large : r-2≤m)
    {d lower : ℝ} (hd : HasDensity k r d) (hl : HasDensity (k-2) (r-2) lower) :
    2*(r.factorial : ℝ)*(Hypergraph.cliqueExtremalNumber (m+1) r k : ℝ) +
      (r.factorial : ℝ)*((m+1 : ℕ) : ℝ)*(m.choose (r-2) : ℝ)*lower ≤
      2*d*((m+1 : ℕ) : ℝ)^r := by
  have pos : 0<(m.choose (r-2) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos large)
  have estimate := (le_div_iff₀ pos).mp (density_le_finite large hl)
  have scaled := mul_le_mul_of_nonneg_left estimate
    (show 0≤(r.factorial : ℝ)*((m+1 : ℕ) : ℝ) by positivity)
  have main := density_correction (by omega : 0<m) hr hk hd
  linarith only [scaled,main]

/-- Finite upper control of the approach to the limiting edge proportion.
The term subtracted in the numerator comes from the lower-rank clique problem. -/
theorem density_error {m r k : ℕ} (hr : 4≤r) (hk : r≤k) (large : r≤m+1)
    {d lower : ℝ} (hd : HasDensity k r d) (hl : HasDensity (k-2) (r-2) lower) :
    let n := m+1
    0 ≤ edgeDensity n k r - d ∧
    (2*(r.factorial : ℝ)*(n.choose r : ℝ))*(edgeDensity n k r-d) ≤
      2*d*((n : ℝ)^r-(r.factorial : ℝ)*(n.choose r : ℝ)) -
      (r.factorial : ℝ)*(n : ℝ)*(m.choose (r-2) : ℝ)*lower := by
  dsimp only
  refine ⟨sub_nonneg.mpr (density_le_finite large hd),?_⟩
  have p : 0<((m+1).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos large)
  have replace : edgeDensity (m+1) k r * ((m+1).choose r : ℝ) =
      (Hypergraph.cliqueExtremalNumber (m+1) r k : ℝ) := by
    unfold edgeDensity
    field_simp
  have base := two_density_bound hr hk (by omega : r-2 ≤ m) hd hl
  rw [←replace] at base
  linarith only [base]

end FleetHelpers.LinkExtension
