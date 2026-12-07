import Stripes
import PartialStripe

/-! A partial projection of a physical oblong packing must pass the two-axis
stripe test. The weights in this statement are half-cell charges, as in the
event-schedule enumerator. -/

namespace W101.EventStripes
open W101.Stripes W101.PartialStripes

theorem signed_of_sum {weights : List Int} {v : Int} (h : SignedSum weights v) : Signed weights v := by
  induction h with
  | nil => rfl
  | plus e _ ih =>
    left
    have eq (u : Int) : e + u - e = u := by omega
    simpa only [eq] using ih
  | minus e _ ih =>
    right
    have eq (u : Int) : -e + u + e = u := by omega
    simpa only [eq] using ih

def weights (ts : List Tile) : List Int := ts.map (fun a => evenSide a.label / 2)

theorem twice_evenSide (k : Nat) : 2 * (evenSide k / 2) = evenSide k := by
  unfold evenSide
  split <;> omega

theorem doubled_weights (ts : List Tile) :
    (weights ts).map (fun w => 2*w) = ts.map (fun a => evenSide a.label) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    change 2 * (evenSide a.label / 2) :: (weights ts).map (fun w => 2*w) =
      evenSide a.label :: ts.map (fun t => evenSide t.label)
    rw [twice_evenSide, ih]

theorem signed_twice (ws : List Int) (v : Int) :
    Signed (ws.map (fun w => 2*w)) (2*v) ↔ Signed ws v := by
  induction ws generalizing v with
  | nil => change 2*v = 0 ↔ v = 0; omega
  | cons w ws ih =>
    simp only [List.map_cons, Signed]
    rw [show 2*v-2*w = 2*(v-w) by omega, show 2*v+2*w = 2*(v+w) by omega, ih, ih]

theorem sums (ts : List Tile) :
    chargeSum (fun a => a.columns + a.rows) ts = chargeSum Tile.columns ts + chargeSum Tile.rows ts ∧
    chargeSum (fun a => a.columns - a.rows) ts = chargeSum Tile.columns ts - chargeSum Tile.rows ts := by
  induction ts with
  | nil => decide
  | cons a ts ih => simp only [chargeSum]; omega

theorem zero_rows (ts : List Tile) (h : ∀ t ∈ ts, t.rows = 0) : chargeSum Tile.rows ts = 0 := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun t mem => h t (List.mem_cons_of_mem a mem))
    simp [chargeSum, ha, ht]

/-- Every actual completion whose column and row charges cancel must attain
the same two signed sums used by the 40-label event search. -/
theorem necessary (fixed free : List Tile) (c d : Int) (horizontal : ∀ t ∈ fixed, t.rows = 0)
    (fixedColumns : chargeSum Tile.columns fixed = 2*c)
    (cancelX : chargeSum Tile.columns free = -(2*c))
    (cancelY : chargeSum Tile.rows free = -(2*d)) :
    Signed (weights fixed) c ∧ Signed (weights free) (-c-d) ∧ Signed (weights free) (-c+d) := by
  have half (ts : List Tile) (v : Int) (h : Signed (ts.map (fun a => evenSide a.label)) (2*v)) :
      Signed (weights ts) v := by
    apply (signed_twice _ _).mp
    rw [doubled_weights]
    exact h
  have fixedS := signed_of_sum (two_signed_sums fixed).1
  have plusS := signed_of_sum (two_signed_sums free).1
  have minusS := signed_of_sum (two_signed_sums free).2
  rw [(sums fixed).1, fixedColumns, zero_rows fixed horizontal, Int.add_zero] at fixedS
  rw [(sums free).1, cancelX, cancelY, show -(2*c) + -(2*d) = 2*(-c-d) by omega] at plusS
  rw [(sums free).2, cancelX, cancelY, show -(2*c) - -(2*d) = 2*(-c+d) by omega] at minusS
  exact ⟨half _ _ fixedS, half _ _ plusS, half _ _ minusS⟩

#print axioms signed_of_sum
#print axioms doubled_weights
#print axioms signed_twice
#print axioms necessary
end W101.EventStripes
