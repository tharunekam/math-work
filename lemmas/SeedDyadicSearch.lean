import SeedDyadicCoefficients
import SeedSuffixRecurrence
import Mathlib.Data.Nat.Log

/-! Finite envelopes for the dyadic coefficient inequalities, with the sharp
tests restricted to the small exponents needed by the four certificates. -/

namespace SeedDyadicSearch

open SeedDyadicCoefficients (rowC complementC)
open SeedSuffixRecurrence (loss)

def sharpBudget (r b : Nat) := (53 * complementC b - 1) * (2 * rowC b - 1) * 2057^(r-1)

def lossSharp (r b : Nat) := Nat.log 53 (sharpBudget r b) - 1

theorem lossSharp_le (r b : Nat) :
    53^(lossSharp r b + 1) ≤ (53 * complementC b - 1) * (2 * rowC b - 1) * 2057^(r-1) := by
  change 53^(lossSharp r b + 1) ≤ sharpBudget r b
  have hc : 1029 ≤ rowC b := Nat.le_max_left .. 
  have hh : 1 ≤ complementC b := Nat.le_max_left ..
  have factor := Nat.mul_le_mul (show 52 ≤ 53 * complementC b - 1 by omega)
      (show 2057 ≤ 2 * rowC b - 1 by omega)
  have power : 1 ≤ 2057^(r-1) := Nat.one_le_pow _ _ (by decide)
  have budget : 53 ≤ sharpBudget r b := by
    unfold sharpBudget
    have e := Nat.mul_le_mul factor power
    omega
  have pos := Nat.log_pos (by decide : 1 < 53) budget
  unfold lossSharp
  rw [Nat.sub_add_cancel pos]
  exact Nat.pow_log_le_self _ (by omega)

abbrev Fits (D0 t P r U b : Nat) :=
  b + lossSharp r b ≤ U ∧ 2*P*(2*rowC b - 1)*2057^(t-1) ≤ 53^D0+1

def greatest (p : Nat → Prop) [DecidablePred p] : Nat → Nat
  | 0 => 0
  | k+1 => if p (k+1) then k+1 else greatest p k

theorem greatest_le (p : Nat → Prop) [DecidablePred p] (k : Nat) : greatest p k ≤ k := by
  induction k with
  | zero => simp [greatest]
  | succ k ih => simp only [greatest]; split <;> omega

theorem greatest_good (p : Nat → Prop) [DecidablePred p] (k : Nat) :
    greatest p k = 0 ∨ p (greatest p k) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => simp only [greatest]; split <;> simp_all

theorem greatest_dominates (p : Nat → Prop) [DecidablePred p] {b k : Nat}
    (bound : b ≤ k) (good : p b) : b ≤ greatest p k := by
  induction k with
  | zero => simpa [greatest] using bound
  | succ k ih =>
    simp only [greatest]
    split
    next _ => exact bound
    next no =>
      apply ih
      by_contra h
      have eq : b = k+1 := by omega
      subst b
      exact no good

private def chosen (D0 t P r U cap : Nat) :=
  if 64 < cap then cap else greatest (Fits D0 t P r U) cap

private theorem chosen_le (D0 t P r U cap : Nat) : chosen D0 t P r U cap ≤ cap := by
  unfold chosen; split
  next _ => exact Nat.le_refl _
  next _ => exact greatest_le _ _

private theorem dominated {D0 t P r U cap b : Nat} (hc : b ≤ cap)
    (good : b ≤ 64 → Fits D0 t P r U b) : b ≤ chosen D0 t P r U cap := by
  unfold chosen; split
  next _ => exact hc
  next h => exact greatest_dominates _ hc (good (by omega))

private theorem chosen_mono {a a' t P r u v cap cap' : Nat}
    (ha : a ≤ a') (hu : u ≤ v) (hc : cap ≤ cap') :
    chosen a t P r u cap ≤ chosen a' t P r v cap' := by
  have base := chosen_le a t P r u cap
  by_cases large : 64 < cap
  · simp [chosen, large, show 64 < cap' by omega, hc]
  · let p := Fits a t P r u
    have eqn : chosen a t P r u cap = greatest p cap := by simp [chosen, large, p]
    rcases greatest_good p cap with z | h
    · simp [eqn, z]
    · apply dominated (Nat.le_trans base hc)
      intro _
      change Fits a t P r u (greatest p cap) at h
      rw [eqn]
      exact ⟨h.1.trans hu, h.2.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) ha) 1)⟩

def advance (m D0 t P r U : Nat) : Nat :=
  U + chosen D0 t P r U (min (m/3) (U-loss r))

theorem row_sound {m D0 t P r U b : Nat} (cap : b ≤ m/3) (coarse : b + loss r ≤ U)
    (sharp : b ≤ 64 → b + lossSharp r b ≤ U)
    (product : b ≤ 64 → 2*P*(2*rowC b - 1)*2057^(t-1) ≤ 53^D0+1) :
    U+b ≤ advance m D0 t P r U :=
  Nat.add_le_add_left (dominated (Nat.le_min.mpr ⟨cap, by omega⟩) (fun h => ⟨sharp h, product h⟩)) U

theorem advance_mono {m a a' t P r u v : Nat} (ha : a ≤ a') (hu : u ≤ v) :
    advance m a t P r u ≤ advance m a' t P r v :=
  Nat.add_le_add hu (chosen_mono ha hu (Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans (Nat.sub_le_sub_right hu _)⟩))

def run (m D0 t P : Nat) : Nat → Nat → Nat
  | 0, U => U
  | r+1, U => run m D0 t P r (advance m D0 t P (r+1) U)

theorem run_mono {m a a' t P : Nat} (n : Nat) (ha : a ≤ a') {u v : Nat} (hu : u ≤ v) :
    run m a t P n u ≤ run m a' t P n v := by
  induction n generalizing u v with
  | zero => exact hu
  | succ n ih => exact ih (advance_mono ha hu)

private theorem exclude {m P t cap D cutoff : Nat}
    (hrun : m ≤ run m D t P t D) (hb : 2*P*2057^t ≤ 53^D+1)
    (hcut : 53^cap+1 < 2*P*2057^cutoff)
    (tested : ∀ i : Fin cutoff, run m cap i.val P i.val cap < m) : cap < D := by
  by_contra h
  have hD : D ≤ cap := by omega
  have powD := Nat.pow_le_pow_right (by decide : 0 < 53) hD
  have ht : t < cutoff := by
    by_contra hx
    have term := Nat.mul_le_mul_left (2*P) (Nat.pow_le_pow_right (by decide : 0 < 2057) (show cutoff ≤ t by omega))
    omega
  have low := tested ⟨t,ht⟩
  change run m cap t P t cap < m at low
  exact (Nat.not_le_of_gt low) (hrun.trans (run_mono t hD hD))

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

/-- Deficit bounds for an ordinary marked seed. -/
theorem bounds {m t D : Nat} (hm : m = 262144 ∨ m = 786432)
    (hrun : m ≤ run m D t 34359738370 t D)
    (hbudget : 2 * 34359738370 * 2057^t ≤ 53^D+1) :
    (m = 262144 → 39 ≤ D) ∧ (m = 786432 → 42 ≤ D) := by
  rcases hm with rfl | rfl
  · have h := exclude (cap := 38) (cutoff := 17) hrun hbudget (by decide +kernel) (by decide +kernel)
    exact ⟨fun _ => h, by omega⟩
  · have h := exclude (cap := 41) (cutoff := 19) hrun hbudget (by decide +kernel) (by decide +kernel)
    exact ⟨by omega, fun _ => h⟩

/-- Deficit bounds for the stronger prime-progression lower bound. -/
theorem bounds_large {m t D : Nat} (hm : m = 262144 ∨ m = 786432)
    (hrun : m ≤ run m D t 786432000000002 t D)
    (hbudget : 2 * 786432000000002 * 2057^t ≤ 53^D+1) :
    (m = 262144 → 41 ≤ D) ∧ (m = 786432 → 43 ≤ D) := by
  rcases hm with rfl | rfl
  · have h := exclude (cap := 40) (cutoff := 17) hrun hbudget (by decide +kernel) (by decide +kernel)
    exact ⟨fun _ => h, by omega⟩
  · have h := exclude (cap := 42) (cutoff := 18) hrun hbudget (by decide +kernel) (by decide +kernel)
    exact ⟨by omega, fun _ => h⟩

end SeedDyadicSearch
