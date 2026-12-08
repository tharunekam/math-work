module
prelude
public import WitegTrialPrime
public import Init.Data.List.Count
public import Init.Data.List.Nat.Range
public import Init.Data.Bool
public import Init.Data.Int.Pow
public import Init.Data.Nat.Lemmas

public section
namespace WitegBoundedPrimeRank

/-- Any decidable prime predicate with the bounded-divisor specification has
the exact registered bit at the rank of every eligible base. -/
theorem rank_eq {prime : Nat → Prop} [DecidablePred prime]
    (spec : ∀ q : Nat, prime q ↔ 2 ≤ q ∧ ∀ m < q, m ∣ q → m = 1)
    {w : Nat} (lo : 2626 ≤ w) (hi : w ≤ 24989) (mod4 : w%4 = 1) (hp : prime w) :
    WitegMaskTables.registeredMask.testBit
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q%4=1 ∧ prime q))) = WitegMaskTables.kept w := by
  have equiv (q : Nat) (high : q ≤ 24989) :
      WitegMaskTables.eligible q = true ↔ 2626 ≤ q ∧ q%4=1 ∧ prime q := by
    simp only [WitegMaskTables.eligible,decide_eq_true_eq]
    constructor
    · rintro ⟨low,r,good⟩
      exact ⟨low,r,(spec q).mpr ((WitegTrialPrime.gcd_iff_prime_def low high).mp good)⟩
    · rintro ⟨low,r,good⟩
      exact ⟨low,r,(WitegTrialPrime.gcd_iff_prime_def low high).mpr ((spec q).mp good)⟩
  have counts : (List.range w).countP (fun q => decide (2626 ≤ q ∧ q%4=1 ∧ prime q)) =
      WitegRankScan.rank WitegMaskTables.eligible w := by
    apply List.countP_congr
    intro q hq
    have below := List.mem_range.mp hq
    simpa only [decide_eq_true_eq] using (equiv q (by omega)).symm
  rw [counts]
  exact WitegMaskTables.mask_eq_kept hi ((equiv w hi).mpr ⟨lo,mod4,hp⟩)

/-- The registered binary-height assumptions imply the mod-four requirement
of the rank computation. -/
theorem residue_of_height {w s : Nat} (lo : 1 ≤ w) (hs : 1 ≤ s) (h : 2^(s+1) ∣ w-1) :
    w % 4 = 1 := by
  have pow : 4 ∣ 2^(s+1) := Nat.pow_dvd_pow 2 (by omega : 2≤s+1)
  have mod := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans pow h)
  omega

end WitegBoundedPrimeRank
