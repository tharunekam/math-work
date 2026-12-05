import Rule30EasternOddScales
import Rule30FirstDiscrepancy

/-!
# The exact first difference between mirror columns of the Rule 30 singleton

Rule30PrizeKit's `Rule30ColumnSeparation.mirror_columns_distinguishable`
(revision `b388c9f`) proves a uniform bound of 18 ticks after first arrival.
This refines that bound to an exact age for each two-adic order of the
displacement. The right-edge certificate uses the same finite-window method
as the sponsor's `right_cycle`, projected to the nineteen bits needed here.
The dyadic eastern ages are tabulated in R30-20261103-84a42c, the sponsor's
Rule30ConeCube. Combining these values with the western prefix determines
which mirror column is black at the first disagreement.
-/

namespace W51.MirrorFirst

open W51.DyadicAncestors W51.Rewind W51.EasternFirstArrival W51.EasternOddScales
open W51.FirstDiscrepancy

/-- First mirror discrepancy at a displacement equal to 2^k times an odd number. -/
def age (k : ℕ) : ℕ :=
  if k=0 then 1 else if k=1 then 3 else if k=2 then 4 else if k=3 then 6
  else if k=4 then 7 else if k=5 then 9 else if k=6 then 15 else if k=7 then 16 else 18

private def advance (x : ℕ) : ℕ := (x ^^^ ((x <<< 1) ||| (x <<< 2))) % (2^19)

def front : ℕ → ℕ
  | 0 => 1
  | t+1 => advance (front t)

private theorem advance_bit (x j : ℕ) (hj : j < 19) :
    (advance x).testBit j = step x.testBit j := by
  simp only [advance, Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases j with _ | _ | i
  · simp [step]
  · simp [step]
  · simp [step, show 1 ≤ i+2 by omega, show 2 ≤ i+2 by omega,
      show i+2-1=i+1 by omega]

theorem accurate (t j : ℕ) (hj : j < 19) : (front t).testBit j = actual t j := by
  induction t generalizing j with
  | zero => interval_cases j <;> decide +kernel
  | succ t ih =>
    have tick : actual (t+1) = step (actual t) := by simpa using actual_add t 1
    rw [tick]
    exact (advance_bit (front t) j hj).trans
      (step_local _ _ j (fun i hi => ih i (by omega)))

private theorem small_age (k : ℕ) (hk : k < 8) : age k < 19 := by
  interval_cases k <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem table : ∀ k : Fin 8, ∀ j : Fin 19, j.val ≤ age k.val →
    ((front 0).testBit j.val = (front (2^k.val)).testBit j.val ↔ j.val < age k.val) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem return_256 : front 256 = front 0 := by decide +kernel

/-- The nineteen-bit readout from the eastern edge repeats from time zero. -/
theorem front_period (t : ℕ) : front (t+256) = front t := by
  induction t with
  | zero => exact return_256
  | succ t ih =>
    change advance (front (t+256)) = advance (front t)
    exact congrArg advance ih

private theorem east_small (k : ℕ) (hk : k < 8) :
    firstMismatch (2^k) (Nat.two_pow_pos _) = age k := by
  have bits (j : ℕ) (hj : j ≤ age k) :
      (actual 0 j = actual (2^k) j ↔ j < age k) := by
    have width : j < 19 := lt_of_le_of_lt hj (small_age k hk)
    rw [← accurate 0 j width, ← accurate (2^k) j width]
    exact table ⟨k,hk⟩ ⟨j,width⟩ hj
  have initial := first_at_depth 0 (2^k) (age k)
    (fun j hj => (bits j (by omega)).mpr hj)
    (fun equal => (Nat.lt_irrefl _) ((bits _ (Nat.le_refl _)).mp equal))
  rcases lt_trichotomy (firstMismatch (2^k) (Nat.two_pow_pos _)) (age k) with h | h | h
  · exact False.elim (firstMismatch_spec (2^k) (Nat.two_pow_pos _) (initial.1 _ h))
  · exact h
  · exact False.elim (initial.2 (firstMismatch_min (2^k) (Nat.two_pow_pos _) (age k) h))

private theorem east_large (k : ℕ) (hk : 8 ≤ k) : 18 < firstMismatch (2^k) (Nat.two_pow_pos _) := by
  have rows (j : ℕ) (hj : j ≤ 18) : actual 0 j = actual 256 j := by
    rw [← accurate 0 j (by omega), ← accurate 256 j (by omega), return_256]
  have common := (prefix_iff 0 256 18).mpr rows
  have past : 18 < firstMismatch (2^8) (Nat.two_pow_pos _) := by
    by_contra! tooSoon
    exact firstMismatch_spec (2^8) (Nat.two_pow_pos _) (common _ tooSoon)
  exact past.trans_le (dyadic_strict.monotone hk)

private def westAge (k : ℕ) : ℕ := if k=0 then 3 else if k=1 then 8 else 18

private theorem west_age (k a : ℕ) : mismatchAge (2^k*(2*a+1)) = westAge k := by
  rcases k with _ | _ | i
  · simp only [pow_zero, one_mul, mismatchAge, westAge]
    simp [show (2*a+1)%2=1 by omega]
  · simp only [pow_one, mismatchAge, westAge]
    simp [show (2*(2*a+1))%2=0 by omega, show (2*(2*a+1))%4=2 by omega]
  · have mul : 2^(i+2)*(2*a+1) = 4*(2^i*(2*a+1)) := by rw [pow_add]; ring
    change mismatchAge (2^(i+2)*(2*a+1)) = westAge (i+2)
    rw [mul]
    simp [mismatchAge, westAge, show 4*(2^i*(2*a+1))%2=0 by omega,
      show 4*(2^i*(2*a+1))%4=0 by omega]

private theorem east_window (d r : ℕ) (hd : 0 < d) (hr : r ≤ firstMismatch d hd) :
    (Rule30.state (d+r) (d : ℤ) = Rule30.centerColumn r ↔ r < firstMismatch d hd) := by
  rcases lt_or_eq_of_le hr with h | rfl
  · exact iff_of_true
      (by simpa [trace, Rule30.centerColumn] using (firstMismatch_min d hd r h).symm) h
  · exact iff_of_false
      (by simpa [trace, Rule30.centerColumn] using (Ne.symm (firstMismatch_spec d hd)))
      (Nat.lt_irrefl _)

/-- For m = 2^k (2a+1), mirror columns agree at ages below the given cutoff
and differ at that age, measured from their simultaneous first arrival. -/
theorem exact_mirror (k a r : ℕ) (bound : r ≤ age k) :
    let m := 2^k*(2*a+1)
    (Rule30.state (m+r) (-(m : ℤ)) = Rule30.state (m+r) (m : ℤ) ↔ r < age k) := by
  let m := 2^k*(2*a+1)
  have hm : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  change (Rule30.state (m+r) (-(m : ℤ)) = Rule30.state (m+r) (m : ℤ) ↔ r < age k)
  have west : mismatchAge m = westAge k := west_age k a
  have east : firstMismatch m hm = firstMismatch (2^k) (Nat.two_pow_pos _) :=
    firstMismatch_odd_factor (2^k) a (Nat.two_pow_pos _)
  by_cases small : k < 8
  · have older : age k < westAge k := by interval_cases k <;> decide
    have w := (western_first_discrepancy m r hm (by omega)).mpr (by omega)
    have eastCut := east.trans (east_small k small)
    have e := east_window m r hm (by omega)
    rw [w]
    exact eq_comm.trans (e.trans (by rw [eastCut]))
  · have endAge : age k = 18 := by unfold age; split_ifs <;> omega
    have westCut : mismatchAge m = age k := by
      rw [west, endAge]
      simp [westAge, show k ≠ 0 by omega, show k ≠ 1 by omega]
    have farther := east_large k (by omega)
    have e := (east_window m r hm (by omega)).mpr (by omega)
    rw [e]
    exact (western_first_discrepancy m r hm (by omega)).trans (by rw [westCut])

private theorem center_bit (r : ℕ) (hr : r < 19) :
    Rule30.centerColumn r = (front r).testBit r := by
  rw [accurate r r hr]
  simp [Rule30.centerColumn, actual]

private theorem center_small (k : ℕ) (small : k < 8) :
    Rule30.centerColumn (age k) = !(decide (k = 3 ∨ k = 4)) := by
  rw [center_bit _ (small_age k small)]
  interval_cases k <;> decide +kernel

private theorem complement_of_ne {u v : Bool} (h : u ≠ v) : u = !v := by
  cases u <;> cases v <;> simp_all

/-- At the first mirror disagreement the eastern bit is black exactly at
two-adic orders three and four. The western bit has the complementary color. -/
theorem colors (k a : ℕ) :
    let m := 2^k*(2*a+1)
    let east := decide (k = 3 ∨ k = 4)
    Rule30.state (m+age k) (m : ℤ) = east ∧
      Rule30.state (m+age k) (-(m : ℤ)) = !east := by
  let m := 2^k*(2*a+1)
  have hm : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  let east := decide (k = 3 ∨ k = 4)
  change Rule30.state (m+age k) (m : ℤ) = east ∧
    Rule30.state (m+age k) (-(m : ℤ)) = !east
  have westCut : mismatchAge m = westAge k := west_age k a
  have west : Rule30.state (m+age k) (-(m : ℤ)) = !east := by
    by_cases small : k < 8
    · have older : age k < westAge k := by interval_cases k <;> decide
      exact ((western_first_discrepancy m (age k) hm (by omega)).mpr (by omega)).trans
        (center_small k small)
    · have late : age k = 18 := by unfold age; split_ifs <;> omega
      have cut : mismatchAge m = 18 := by
        rw [westCut]
        simp [westAge, show k ≠ 0 by omega, show k ≠ 1 by omega]
      have center : Rule30.centerColumn 18 = false :=
        (center_bit 18 (by decide)).trans (by decide +kernel)
      have bad : Rule30.state (m+18) (-(m : ℤ)) ≠ Rule30.centerColumn 18 := by
        intro eq
        have early := (western_first_discrepancy m 18 hm (by omega)).mp eq
        omega
      have different := complement_of_ne bad
      rw [center] at different
      have eastFalse : east = false := by
        simp [east, show k ≠ 3 by omega, show k ≠ 4 by omega]
      simpa only [late, eastFalse] using different
  have bad : Rule30.state (m+age k) (m : ℤ) ≠ Rule30.state (m+age k) (-(m : ℤ)) := by
    intro eq
    exact Nat.lt_irrefl _ ((exact_mirror k a (age k) (le_refl _)).mp eq.symm)
  refine ⟨?_, west⟩
  simpa only [west, Bool.not_not] using complement_of_ne bad

private theorem factor : ∀ m : ℕ, 0 < m → ∃ k a : ℕ, m = 2^k*(2*a+1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro positive
    by_cases odd : m%2 = 1
    · refine ⟨0, m/2, ?_⟩
      rw [pow_zero, one_mul]
      omega
    · obtain ⟨k, a, product⟩ := ih (m/2) (by omega) (by omega)
      refine ⟨k+1, a, ?_⟩
      calc
        m = 2*(m/2) := by omega
        _ = 2^(k+1)*(2*a+1) := by rw [product, pow_succ]; ring

/-- Every positive mirror distance has the displayed exact first differing
age. In particular the age eighteen bound is attained at every positive
multiple of 256. -/
theorem every_distance (m : ℕ) (positive : 0 < m) :
    ∃ k a : ℕ, m = 2^k*(2*a+1) ∧ ∀ r ≤ age k,
      (Rule30.state (m+r) (-(m : ℤ)) = Rule30.state (m+r) (m : ℤ) ↔ r < age k) := by
  obtain ⟨k, a, rfl⟩ := factor m positive
  exact ⟨k, a, rfl, fun r bound => exact_mirror k a r bound⟩

/-- The uniform age-eighteen bound is attained at every positive multiple
of 256, including multiples with further powers of two. -/
theorem sharp_on_multiples (b r : ℕ) (hr : r ≤ 18) :
    let m := 256*(b+1)
    (Rule30.state (m+r) (-(m : ℤ)) = Rule30.state (m+r) (m : ℤ) ↔ r < 18) := by
  obtain ⟨k, a, product⟩ := factor (b+1) (by omega)
  have scale : 256*(b+1) = 2^(k+8)*(2*a+1) := by rw [product, pow_add]; ring
  have large : age (k+8) = 18 := by unfold age; split_ifs <;> omega
  change (Rule30.state (256*(b+1)+r) (-((256*(b+1) : ℕ) : ℤ)) =
    Rule30.state (256*(b+1)+r) ((256*(b+1) : ℕ) : ℤ) ↔ r < 18)
  rw [scale]
  simpa only [large] using exact_mirror (k+8) a r (by omega)

end W51.MirrorFirst
