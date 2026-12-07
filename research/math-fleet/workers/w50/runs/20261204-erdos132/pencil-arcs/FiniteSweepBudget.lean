import Mathlib

namespace Erdos132.FiniteSweepBudget
open Finset
open scoped Classical

/-- A line sweep reverses m membership signs. A marked event is confined
to the lower k or upper k counts, so it cannot increase the middle part
of the sweep potential. -/
theorem extreme_steps (m k : ℕ) (count : ℕ→ℕ) (Y : Finset ℕ) (valid : Y⊆range m)
    (start : count 0≤k) (finish : m-k≤count m)
    (step : ∀i<m,count (i+1)≤count i+1)
    (outside : ∀i∈Y,count (i+1)≤k ∨ m-k≤count i ∨ count (i+1)≤count i) :
    Y.card≤2*k := by
  classical
  let clip (i : ℕ) := min (m-2*k) (count i-k)
  let fee (i : ℕ) : ℕ := if i∈Y then 0 else 1
  have inc (i : ℕ) (hi : i<m) : clip (i+1)≤clip i+fee i := by
    have small := step i hi
    dsimp [clip,fee]
    by_cases mark : i∈Y
    · simp only [if_pos mark,Nat.add_zero]
      rcases outside i mark with h|h|h <;> omega
    · simp only [if_neg mark]
      omega
  have upto (j : ℕ) (hj : j≤m) : clip j≤clip 0+∑i∈range j,fee i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have old := ih (by omega)
      have now := inc j (by omega)
      rw [sum_range_succ]
      omega
  have middle := upto m le_rfl
  have ends : clip 0=0 ∧ clip m=m-2*k := by dsimp [clip]; omega
  rw [ends.1,ends.2,zero_add] at middle
  let payable := (range m).filter (fun i=>i∉Y)
  have sumCard : (∑i∈range m,fee i)=payable.card := by
    simpa only [fee,payable,ite_not] using
      (sum_boole (fun i=>i∉Y) (range m) :
        (∑i∈range m,if i∉Y then (1:ℕ) else 0)=((range m).filter (fun i=>i∉Y)).card)
  have complement : payable=range m\Y := by ext i; simp [payable]
  rw [sumCard,complement,card_sdiff_of_subset valid,card_range] at middle
  have room : Y.card≤m := by simpa using card_le_card valid
  omega

end Erdos132.FiniteSweepBudget
#print axioms Erdos132.FiniteSweepBudget.extreme_steps
