import Mathlib

/- Exact certificates for all three early exits in a window subset walk.
   Requires StepSemantics, TerminalWindow, and TerminalWindowErase. -/
open scoped BigOperators

namespace FleetCertificate

theorem Witness.window_subset_abundance {s : State} (w : Witness s)
    (E : Finset ℕ) (sub : E ⊆ w.support) :
    2 ^ s.exponent * (∏ r ∈ E, (r + 1)) < 9 * s.budget * (∏ r ∈ E, r) := by
  classical
  let A := ∏ r ∈ w.support \ E, (r + 1)
  let B := ∏ r ∈ w.support \ E, r
  let S := ∏ r ∈ E, (r + 1)
  let D := ∏ r ∈ E, r
  let P := 2 ^ (w.p - s.exponent)
  have bp : 0 < B := Finset.prod_pos (fun r hr =>
    w.support_positive r (Finset.mem_sdiff.mp hr).1)
  have sp : 0 < S := Finset.prod_pos (fun r _ => Nat.succ_pos r)
  have ba : B ≤ A := FleetGapAfter383.prod_id_le_prod_succ (w.support \ E)
  have pv := w.exponent_small.trans w.p_large
  have two : 2 ^ w.p = P * 2 ^ s.exponent := by
    dsimp [P]
    rw [← pow_add,Nat.sub_add_cancel pv]
  have bs : A * S = ∏ r ∈ w.support, (r + 1) := Finset.prod_sdiff sub
  have bd : B * D = ∏ r ∈ w.support, r := Finset.prod_sdiff sub
  have balance : (P * 2 ^ s.exponent + 1) * (A * S) =
      P * (9 * s.budget) * (B * D) := by
    rw [← two, bs, bd]
    exact w.balance
  have positive := Nat.mul_pos sp bp
  have paid : (P * B) * (2 ^ s.exponent * S) < (P * B) * (9 * s.budget * D) := by
    calc
      (P * B) * (2 ^ s.exponent * S) = (P * 2 ^ s.exponent) * (S * B) := by ring
      _ < (P * 2 ^ s.exponent + 1) * (S * B) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) positive
      _ ≤ (P * 2 ^ s.exponent + 1) * (S * A) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left S ba)
      _ = (P * 2 ^ s.exponent + 1) * (A * S) := by ring
      _ = _ := by rw [balance]; ring
  exact Nat.lt_of_mul_lt_mul_left paid

theorem window_partial_cost_dvd (E selected : Finset ℕ) (D : ℕ)
    (sub : selected ⊆ E) (all_paid : FleetTerminalWindow.oddSpend E ∣ D) :
    FleetTerminalWindow.oddSpend selected ∣ D :=
  (Finset.prod_dvd_prod_of_subset selected E FleetOddTerminalCost.oddCost sub).trans all_paid

theorem Witness.window_nonempty_of_cutoff {s : State} (w : Witness s) (T : ℕ)
    (need : s.needDen < s.needNum) (covers : cutoff s < T) :
    (FleetTerminalWindow.window w.support T).Nonempty := by
  classical
  have nonempty : w.support.Nonempty := ⟨w.reserved,w.reserved_mem⟩
  let r := w.support.min' nonempty
  have mem := w.support.min'_mem nonempty
  have least : ∀ q ∈ w.support, r ≤ q := fun q hq => w.support.min'_le q hq
  exact ⟨r,FleetTerminalWindow.window_mem.mpr
    ⟨mem,(w.minimum_le_cutoff r least need).trans_lt covers⟩⟩

theorem window_suffix_upper (actual selected rest : Finset ℕ) (g : ℕ → ℚ)
    (present : selected ⊆ actual) (cover : actual ⊆ selected ∪ rest)
    (nonnegative : ∀ q ∈ actual, 0 ≤ g q) :
    (∏ q ∈ actual, g q) ≤ (∏ q ∈ selected, g q) * (∏ q ∈ rest, max 1 (g q)) := by
  classical
  have tail : actual \ selected ⊆ rest := by
    intro q hq
    obtain ⟨inside,outside⟩ := Finset.mem_sdiff.mp hq
    exact (Finset.mem_union.mp (cover inside)).resolve_left outside
  have bounded := FleetTerminalWindow.exchange_product_upper rest (actual \ selected) g tail
    (fun q hq => nonnegative q (Finset.mem_sdiff.mp hq).1)
  have nonneg : (0 : ℚ) ≤ ∏ q ∈ selected, g q :=
    Finset.prod_nonneg (fun q hq => nonnegative q (present hq))
  calc
    (∏ q ∈ actual, g q) =
        (∏ q ∈ actual \ selected, g q) * (∏ q ∈ selected, g q) :=
          (Finset.prod_sdiff present).symm
    _ ≤ (∏ q ∈ rest, max 1 (g q)) * (∏ q ∈ selected, g q) :=
      mul_le_mul_of_nonneg_right bounded nonneg
    _ = _ := by ring

end FleetCertificate
