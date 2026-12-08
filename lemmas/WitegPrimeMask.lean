module

public import WitegMaskTables
public import Mathlib.Data.Nat.Prime.Factorial

public section

/-! Convert the finite scan's divisibility predicate to the exact primality
predicate in the registered H3. The factorial criterion and its use in the
rank follow the earlier FiniteHeight.lean proof. -/
namespace WitegPrimeMask

private theorem trial_eq : WitegMaskTables.trial = Nat.factorial 158 := by decide +kernel

theorem prime_iff_gcd {q : ℕ} (lo : 2626 ≤ q) (hi : q ≤ 24989) :
    q.Prime ↔ Nat.gcd q WitegMaskTables.trial = 1 := by
  rw [trial_eq]
  constructor
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d htwo hs hd
    have hroot : q.sqrt < 159 := Nat.sqrt_lt.mpr (by omega)
    have hdiv : d ∣ Nat.gcd q (Nat.factorial 158) :=
      Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (by omega))
    rw [hc] at hdiv
    have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
    omega

private theorem eligible_iff {q : ℕ} (hi : q ≤ 24989) :
    WitegMaskTables.eligible q = true ↔ (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime) := by
  simp only [WitegMaskTables.eligible, decide_eq_true_eq]
  constructor
  · rintro ⟨lo, mod4, hg⟩
    exact ⟨lo, mod4, (prime_iff_gcd lo hi).mpr hg⟩
  · rintro ⟨lo, mod4, hp⟩
    exact ⟨lo, mod4, (prime_iff_gcd lo hi).mp hp⟩

/-- Equality at the registered rank, for every eligible prime in its full
range. No assumptions about abundance or search-tree correctness occur. -/
theorem registered_rank {w : ℕ} (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (residue : w % 4 = 1) (hp : w.Prime) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) =
      WitegMaskTables.kept w := by
  have counts : (List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime)) =
      WitegRankScan.rank WitegMaskTables.eligible w := by
    apply List.countP_congr
    intro q hq
    have below := List.mem_range.mp hq
    simpa only [decide_eq_true_eq] using (eligible_iff (q := q) (by omega)).symm
  rw [counts]
  exact WitegMaskTables.mask_eq_kept hi ((eligible_iff hi).mpr ⟨lo, residue, hp⟩)

end WitegPrimeMask
