import Mathlib

/- Requires WindowCapSemantics, TerminalWindowErase and
   TerminalWindowExchange. The multiplier is independent of every state. -/
open scoped BigOperators

namespace FleetCertificate

def windowNeedFactor : ℚ :=
  9 * (huge : ℚ) * ((huge - 1 : ℕ) : ℚ) / (((huge + 1 : ℕ) : ℚ) ^ 2)

theorem State.need_as_window_factor (s : State) :
    s.need = windowNeedFactor * (s.budget : ℚ) / (2 : ℚ) ^ s.exponent := by
  have pos : (((huge + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
  simp only [State.need, State.needNum, State.needDen, windowNeedFactor,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp <;> ring

/-- The original numerical requirement is exactly the updated requirement
    multiplied by the chosen primes' ordinary Euler factors. -/
theorem need_batch_exchange (s t : State) (E : Finset ℕ)
    (positive : ∀ r ∈ E, 0 < r)
    (exponent : t.exponent = s.exponent + FleetTerminalWindow.dyadicSpend E)
    (accounted : s.budget * (∏ r ∈ E, r) = FleetTerminalWindow.oddSpend E * t.budget) :
    t.need * (∏ r ∈ E, (((r : ℚ) + 1) / r)) = s.need := by
  classical
  let A := FleetTerminalWindow.dyadicSpend E
  have hn : (∏ r ∈ E, (r + 1)) * t.budget = 2^A * s.budget * (∏ r ∈ E, r) := by
    rw [FleetTerminalWindow.successor_product E]
    calc
      2^A * FleetTerminalWindow.oddSpend E * t.budget =
        2^A * (FleetTerminalWindow.oddSpend E * t.budget) := by ring
      _ = _ := by rw [← accounted]; ring
  have cast_prod (F : Finset ℕ) (f : ℕ → ℕ) :
      ((∏ r ∈ F, f r : ℕ) : ℚ) = ∏ r ∈ F, (f r : ℚ) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih => simp only [Finset.prod_insert ha,Nat.cast_mul,ih]
  have hq : (∏ r ∈ E, ((r : ℚ) + 1)) * (t.budget : ℚ) =
      (2 : ℚ)^A * s.budget * (∏ r ∈ E, (r : ℚ)) := by
    have castEq := congrArg (fun n : ℕ => (n : ℚ)) hn
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,cast_prod,Nat.cast_add,Nat.cast_one] using castEq
  have prodpos : (0 : ℚ) < ∏ r ∈ E, (r : ℚ) :=
    Finset.prod_pos (fun r hr => by exact_mod_cast positive r hr)
  have eu : (t.budget : ℚ) * (∏ r ∈ E, ((r : ℚ) + 1) / r) =
      (2 : ℚ)^A * s.budget := by
    rw [Finset.prod_div_distrib, ← mul_div_assoc]
    exact (div_eq_iff prodpos.ne').mpr (by simpa only [mul_comm (t.budget : ℚ)] using hq)
  rw [t.need_as_window_factor, s.need_as_window_factor, exponent, pow_add]
  change (windowNeedFactor * (t.budget : ℚ) / ((2 : ℚ)^s.exponent * 2^A)) * _ = _
  calc
    _ = (windowNeedFactor / ((2 : ℚ)^s.exponent * 2^A)) *
        ((t.budget : ℚ) * (∏ r ∈ E, ((r : ℚ) + 1) / r)) := by ring
    _ = _ := by rw [eu]; field_simp <;> ring

/-- Each feasible selected subset gives a strictly sufficient upper exchange
    price. A larger suffix product can bound many subsets simultaneously. -/
theorem Witness.need_lt_window_exchange {s t : State} (w : Witness t)
    (E : Finset ℕ) (positive : ∀ r ∈ E, 0 < r)
    (budget : 0 < s.budget)
    (exponent : t.exponent = s.exponent + FleetTerminalWindow.dyadicSpend E)
    (accounted : s.budget * (∏ r ∈ E, r) = FleetTerminalWindow.oddSpend E * t.budget)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (m : ℕ)
    (lower : ∀ q ∈ t.tokens, m ≤ q) :
    let f := linearWeight (linearIncrement composite t.lower m)
    let W := FleetSeparableTokenBound.primeWeight f
    s.need < ((roundedPure composite t.lower : ℚ) / scale) *
      (W s.budget * ∏ r ∈ E, (((r : ℚ) + 1) / r * W r / W (FleetOddTerminalCost.oddCost r))) := by
  classical
  let f := linearWeight (linearIncrement composite t.lower m)
  let W := FleetSeparableTokenBound.primeWeight f
  let P : ℚ := (roundedPure composite t.lower : ℚ) / scale
  let u : ℕ → ℚ := fun r => ((r : ℚ) + 1) / r
  have one : ∀ q, 1 ≤ f q := linearWeight_one_le _
  have pos : (0 : ℚ) < ∏ r ∈ E, u r := Finset.prod_pos (fun r hr => by
    have rr : (0 : ℚ) < r := by exact_mod_cast positive r hr
    exact div_pos (by linarith) rr)
  have priced := FleetTerminalWindow.exchange_identity E s.budget t.budget
    FleetOddTerminalCost.oddCost f u one budget w.budget_positive positive
    (fun r _ => FleetOddTerminalCost.oddCost_pos r) accounted
  have cap : t.need < W t.budget * P := w.need_lt_common_price composite sound small m lower
  calc
    s.need = t.need * (∏ r ∈ E, u r) := (need_batch_exchange s t E positive exponent accounted).symm
    _ < (W t.budget * P) * (∏ r ∈ E, u r) := mul_lt_mul_of_pos_right cap pos
    _ = P * (W t.budget * (∏ r ∈ E, u r)) := by ring
    _ = _ := by rw [priced]

end FleetCertificate
