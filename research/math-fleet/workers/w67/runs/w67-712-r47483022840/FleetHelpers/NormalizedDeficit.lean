import FleetHelpers.DeficitLimit

open Filter
open scoped Topology

namespace FleetHelpers.DeficitLimit

/-- The natural scaling with uniformity r and forbidden clique order k. -/
def normalizedDeficit (r : ℕ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k-1 : ℕ) : ℝ)^(r-1)*(1-d k)

/-- In clique-order indexing, the normalized large-clique deficit converges
to its infimum over k ≥ max 2 r. -/
theorem tendsto_normalizedDeficit (r : ℕ) (d : ℕ → ℝ)
    (upper : ∀ k, max 2 r ≤ k → d k ≤ 1)
    (mono : ∀ i j, max 2 r ≤ i → i ≤ j → d i ≤ d j)
    (join : ∀ k b : ℕ, max 2 r ≤ k → 0 < b →
      (b : ℝ)^(r-1)*(1-d (b*(k-1)+1)) ≤ 1-d k) :
    Tendsto (normalizedDeficit r d) atTop
      (𝓝 (sInf ((normalizedDeficit r d) '' Set.Ici (max 2 r)))) := by
  let K := max 2 r
  let M := K-1
  let D := fun q : ℕ => 1-d (q+1)
  have hK : 2 ≤ K := le_max_left _ _
  have hM : 0 < M := by dsimp [M]; omega
  have shift (q : ℕ) : M ≤ q → K ≤ q+1 := by dsimp [M]; omega
  have nonneg (q : ℕ) (hq : M ≤ q) : 0 ≤ D q := sub_nonneg.mpr (upper _ (shift q hq))
  have anti (i j : ℕ) (hi : M ≤ i) (hij : i ≤ j) : D j ≤ D i :=
    sub_le_sub_left (mono (i+1) (j+1) (shift i hi) (by omega)) 1
  have block (i b : ℕ) (hi : M ≤ i) (hb : 0 < b) :
      (b : ℝ)^(r-1)*D (b*i) ≤ D i := by
    simpa only [D,Nat.add_sub_cancel] using join (i+1) b (shift i hi) hb
  have limit := tendsto_scaled_inf (p := r-1) D hM nonneg anti block
  have equal : ((fun q : ℕ => (q : ℝ)^(r-1)*D q) '' Set.Ici M) =
      ((normalizedDeficit r d) '' Set.Ici K) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q+1,shift q hq,by simp [normalizedDeficit,D]⟩
    · rintro ⟨k,hk,rfl⟩
      have hk' : K ≤ k := hk
      have succ : k-1+1 = k := by omega
      exact ⟨k-1, show M ≤ k-1 by dsimp [M]; omega,by simp [normalizedDeficit,D,succ]⟩
  rw [equal] at limit
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [normalizedDeficit,Nat.add_sub_cancel,D] using limit

end FleetHelpers.DeficitLimit
