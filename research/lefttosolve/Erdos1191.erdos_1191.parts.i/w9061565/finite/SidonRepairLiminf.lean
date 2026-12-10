import SidonRepairDensityTransfer

/-!
# Lower density of hard insertions

Bounds the lower density of insertions requiring many deletions by the difference density.
-/

namespace SidonRepairLiminf

open Filter SidonRepairDensityTransfer ConcreteSidonBlocks

/-- For each fixed deletion budget, the lower asymptotic density of missing
points requiring more deletions is at least that of the positive differences. -/
theorem lower_density_transfer {S : Set ℕ} (inf : S.Infinite) (sid : IsSidon S) (K : ℕ) :
    liminf (fun N : ℕ => (diffCard S N : ℝ)/N) atTop ≤
      liminf (fun N : ℕ => ((hardMarks S K N).card : ℝ)/N) atTop := by
  classical
  let f (n : ℕ) : ℝ := (diffCard S n : ℝ)/n
  let g (n : ℕ) : ℝ := ((hardMarks S K n).card : ℝ)/n
  change liminf f atTop ≤ liminf g atTop
  have lowf : atTop.IsBoundedUnder (· ≥ ·) f := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ f n
    exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n))
  have lowg : atTop.IsBoundedUnder (· ≥ ·) g := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ g n
    exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n))
  have upper : ∀ᶠ n : ℕ in atTop, g n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hc : (hardMarks S K n).card ≤ n := by
      have sub : hardMarks S K n ⊆ Finset.range n := Finset.filter_subset _ _
      simpa using Finset.card_le_card sub
    apply (div_le_iff₀ (show (0:ℝ) < n by exact_mod_cast (show 0<n by omega))).mpr
    simpa using (show ((hardMarks S K n).card : ℝ) ≤ n by exact_mod_cast hc)
  have cob : atTop.IsCoboundedUnder (· ≥ ·) g :=
    isCoboundedUnder_ge_of_eventually_le _ upper
  by_contra! bad
  let ε := (liminf f atTop - liminf g atTop)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have step : ∀ᶠ n : ℕ in atTop, f n ≤ g n+ε := normalized_transfer inf sid K ε hε
  have cob' : atTop.IsCoboundedUnder (· ≥ ·) (fun n => g n+ε) :=
    isCoboundedUnder_ge_of_eventually_le _ (x := 1+ε)
      (upper.mono (fun n h => show g n+ε ≤ 1+ε by linarith))
  have result : liminf f atTop ≤ liminf (fun n => g n+ε) atTop := by
    exact Filter.liminf_le_liminf step
  rw [liminf_add_const atTop g ε cob lowg] at result
  dsimp [ε] at result
  linarith

end SidonRepairLiminf
