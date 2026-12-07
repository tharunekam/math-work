import Ruliology.CellularAutomata.Rule30EtherEdgeZero

/-! Exact departure from the seven-cell ether for a one-sided finite truncation.
The background and its black right edge use Rule30Ether.ether and the sponsor's
Rule30EtherEdgeZero.entry_2_0. The finite row has one black cell at that right
edge and q more black cells to its west. -/

namespace W51.SparseAlternatingEdge

open Ruliology.CellularAutomata
open Rule30Jen (rule)
open Rule30Ether (ether)
open Rule30EtherEdgeZero (IsR30Z etherZ etherZ_congr initRow G G_isR30 G_left
  agree_cone pinned_of_check_tail entry_2_0)

/-- Coordinates are relative to the easternmost black cell of the finite comb. -/
def whole (r : Int → Bool) : Nat → Int → Bool
  | 0, x => r x
  | t+1, x => rule (whole r t (x-1)) (whole r t x) (whole r t (x+1))

private theorem whole_rule (r : Int → Bool) : IsR30Z (whole r) := fun _ _ => rfl

/-- The eastern exterior may be arbitrary after the 21 cells needed for the
sponsor's checked entry at time eight. -/
def background (tail : Int → Bool) (x : Int) : Bool :=
  if x ≤ 21 then initRow 2 0 x else tail x

def omitted (q : Nat) : Int := -(7*((q:Int)+1))

def initial (q : Nat) (tail : Int → Bool) (x : Int) : Bool :=
  if omitted q < x then background tail x else false

private theorem first_eight : ∀ t : Fin 8, ∀ j : Fin 8,
    G 2 0 t (-(j.val : Int)) = etherZ 2 (-(j.val : Int)) t := by decide +kernel

/-- The semi-infinite comb, with its easternmost black cell at zero, carries
the ether on its entire western half at every tick. -/
theorem background_left (tail : Int → Bool) (t : Nat) (x : Int) (hx : x ≤ 0) :
    whole (background tail) t x = etherZ 2 x t := by
  have start (j : Int) (hj : j ≤ 21) : whole (background tail) 0 j = initRow 2 0 j := by
    simp only [whole, background, ite_eq_left hj]
  by_cases late : 8 ≤ t
  · have pinned := pinned_of_check_tail (M := 21) entry_2_0 (by decide)
      (whole_rule (background tail)) start t late
    exact pinned.1 x hx
  · have loc := agree_cone (G_isR30 2 0) (whole_rule (background tail)) 21
      (fun j hj => start j hj) t x (by omega)
    rw [loc]
    by_cases far : x + t < 0
    · exact G_left 2 0 t x far
    · have bound : (-x).toNat < 8 := by omega
      have e := first_eight ⟨t, by omega⟩ ⟨(-x).toNat, bound⟩
      simpa only [show -(((-x).toNat : Nat) : Int) = x by omega] using e

private theorem permutive {a b : Bool} (h : a ≠ b) (c d : Bool) :
    rule a c d ≠ rule b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [rule]

/-- The easternmost difference between two rows moves one site east per tick. -/
theorem front {u v : Nat → Int → Bool} (hu : IsR30Z u) (hv : IsR30Z v) (a : Int)
    (neq : u 0 a ≠ v 0 a) (same : ∀ x, a < x → u 0 x = v 0 x) (t : Nat) :
    u t (a+t) ≠ v t (a+t) ∧ ∀ x, a+t < x → u t x = v t x := by
  induction t with
  | zero => simpa only [Int.natCast_zero, Int.add_zero] using And.intro neq same
  | succ t ih =>
    constructor
    · have left : (a+(t+1:Nat))-1 = a+t := by omega
      rw [hu, hv, left, ih.2 (a+(t+1:Nat)) (by omega),
        ih.2 ((a+(t+1:Nat))+1) (by omega)]
      exact permutive ih.1 _ _
    · intro x hx
      rw [hu, hv, ih.2 (x-1) (by omega), ih.2 x (by omega), ih.2 (x+1) (by omega)]

private theorem absent_black (q : Nat) (tail : Int → Bool) :
    background tail (omitted q) = true := by
  have neg : omitted q < 0 := by unfold omitted; omega
  have rem : (omitted q + (2:Int)) % 7 = 2 := by unfold omitted; omega
  simp only [background, ite_eq_left (show omitted q ≤ 21 by omega), initRow, ite_eq_left neg,
    etherZ, rem]
  decide

private theorem arrives (q : Nat) (tail : Int → Bool) (t : Nat) :
    whole (initial q tail) t (omitted q+t) ≠ whole (background tail) t (omitted q+t) ∧
      ∀ x, omitted q+t < x → whole (initial q tail) t x = whole (background tail) t x := by
  apply front (whole_rule _) (whole_rule _)
  · change initial q tail (omitted q) ≠ background tail (omitted q)
    rw [absent_black, initial, ite_eq_right (by omega)]
    decide
  · intro x hx
    exact ite_eq_left hx

/-- Simultaneous exact first differing time at every site from the omitted
particle through the last black cell, for every western truncation length. -/
theorem departure (q : Nat) (tail : Int → Bool) (x : Int)
    (inside : omitted q ≤ x) (western : x ≤ 0) :
    let n := (x-omitted q).toNat
    (∀ t < n, whole (initial q tail) t x = etherZ 2 x t) ∧
      whole (initial q tail) n x ≠ etherZ 2 x n := by
  let n := (x-omitted q).toNat
  change (∀ t < n, _) ∧ _
  have at_x : omitted q + (n:Int) = x := by dsimp [n]; omega
  constructor
  · intro t ht
    exact ((arrives q tail t).2 x (by omega)).trans (background_left tail t x western)
  · have e := (arrives q tail n).1
    rw [at_x, background_left tail n x western] at e
    exact e

private theorem phase_three (t : Nat) :
    etherZ 2 (-6) t = decide (t%2=1) := by
  have tile : ∀ s : Fin 4, etherZ 2 (-6) s = decide (s.val%2=1) := by decide +kernel
  have e := etherZ_congr (c := 2) (x := -6) (y := -6) (φ := t) (ψ := t%4) rfl (by omega)
  rw [e]
  have h := tile ⟨t%4, by omega⟩
  change etherZ 2 (-6) (t%4) = decide ((t%4)%2=1) at h
  simpa only [show (t%4)%2=t%2 by omega] using h

/-- Relative to the observed column, the q western particles are at
-1-7*j for j<q, and the only eastern particle required is at +6. -/
theorem alternating_lifetime (q : Nat) (tail : Int → Bool) :
    (∀ t < 7*q+1, whole (initial q tail) t (-6) = decide (t%2=1)) ∧
      whole (initial q tail) (7*q+1) (-6) ≠ decide ((7*q+1)%2=1) := by
  have bound : omitted q ≤ -6 := by unfold omitted; omega
  have d := departure q tail (-6) bound (by decide)
  have length : ((-6:Int)-omitted q).toNat = 7*q+1 := by unfold omitted; omega
  simpa only [length, phase_three] using d

private theorem ether_black (x : Int) : etherZ 2 x 0 = decide (x%7=0) := by
  have tile : ∀ j : Fin 7, ether j 0 = decide (j.val=2) := by decide +kernel
  let j : Fin 7 := ⟨((x+2)%7).toNat, by omega⟩
  have v := tile j
  change ether ((x+2)%7).toNat 0 = decide (((x+2)%7).toNat=2) at v
  unfold etherZ
  rw [v]
  by_cases h : x%7=0
  · simp only [decide_eq_true h, decide_eq_true (show ((x+2)%7).toNat=2 by omega)]
  · simp only [decide_eq_false h, decide_eq_false (show ((x+2)%7).toNat≠2 by omega)]

/-- For the all-white eastern exterior the support is exactly q+1 particles. -/
theorem support (q : Nat) (x : Int) :
    initial q (fun _ => false) x = true ↔ ∃ k : Nat, k ≤ q ∧ x = -(7*(k:Int)) := by
  by_cases hleft : omitted q < x
  · by_cases hwest : x < 0
    · have hz : x ≤ 21 := by omega
      simp only [initial, ite_eq_left hleft, background, ite_eq_left hz, initRow, ite_eq_left hwest,
        ether_black, decide_eq_true_eq]
      unfold omitted at hleft
      constructor
      · intro div
        exact ⟨(-x).toNat/7, by omega, by omega⟩
      · rintro ⟨k, _, hk⟩
        omega
    · by_cases zero : x=0
      · subst x
        constructor
        · intro _
          exact ⟨0, Nat.zero_le _, by simp⟩
        · intro _
          simp [initial, hleft, background, initRow]
      · have no : ¬∃ k : Nat, k≤q ∧ x=-(7*(k:Int)) := by
          rintro ⟨k, _, hk⟩
          omega
        simp [initial, hleft, background, initRow, hwest, zero, no]
  · have no : ¬∃ k : Nat, k≤q ∧ x=-(7*(k:Int)) := by
      rintro ⟨k, hk, eq⟩
      unfold omitted at hleft
      omega
    simp [initial, hleft, no]

#print axioms background_left
#print axioms front
#print axioms departure
#print axioms alternating_lifetime
#print axioms support

end W51.SparseAlternatingEdge
