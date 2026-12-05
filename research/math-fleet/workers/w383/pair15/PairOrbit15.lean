import Std.Tactic

namespace PairOrbit15

/-- Bit i of a row mask is the cell at coordinate i. -/
def mask (t : Nat) : Nat :=
  match t % 5 with
  | 0 => 23100
  | 1 => 19271
  | 2 => 31080
  | 3 => 3885
  | _ => 20965

def cell (t i : Nat) : Bool := (mask t).testBit (i % 15)

theorem finite_update :
    ∀ p : Fin 5, ∀ x : Fin 15, cell (p.val + 1) x.val =
      xor (cell p.val (x.val + 14)) (cell p.val x.val || cell p.val (x.val + 1)) := by decide

theorem cell_congr {t s i j : Nat} (ht : t % 5 = s % 5) (hi : i % 15 = j % 15) :
    cell t i = cell s j := by
  simp only [cell, mask, ht, hi]

def lattice (t : Nat) (i : Int) : Bool := cell t (i % 15).toNat

theorem lattice_update (t : Nat) (i : Int) :
    lattice (t + 1) i = xor (lattice t (i - 1)) (lattice t i || lattice t (i + 1)) := by
  let p : Fin 5 := ⟨t % 5, by omega⟩
  let x : Fin 15 := ⟨(i % 15).toNat, by omega⟩
  have hc : lattice (t + 1) i = cell (p.val + 1) x.val :=
    cell_congr (by dsimp [p]; omega) rfl
  have hl : lattice t (i - 1) = cell p.val (x.val + 14) :=
    cell_congr (by dsimp [p]; omega) (by dsimp [x]; omega)
  have hm : lattice t i = cell p.val x.val :=
    cell_congr (by dsimp [p]; omega) rfl
  have hr : lattice t (i + 1) = cell p.val (x.val + 1) :=
    cell_congr (by dsimp [p]; omega) (by dsimp [x]; omega)
  simpa only [hc, hl, hm, hr] using finite_update p x

def whiteAt (t i : Nat) : Nat := if cell t i then 0 else 1

def whites (t : Nat) : Nat := whiteAt t 14 + whiteAt t 0

def total : Nat → Nat
  | 0 => 0
  | n + 1 => total n + whites n

theorem phase_counts :
    [whites 0, whites 1, whites 2, whites 3, whites 4] = [1, 0, 1, 1, 0] := by decide

theorem five_phase_sum : whites 0 + whites 1 + whites 2 + whites 3 + whites 4 = 3 := by decide

theorem whites_repeat (m r : Nat) : whites (5 * m + r) = whites r := by
  have phase : (5 * m + r) % 5 = r % 5 := by omega
  have a : cell (5 * m + r) 14 = cell r 14 := cell_congr phase rfl
  have b : cell (5 * m + r) 0 = cell r 0 := cell_congr phase rfl
  simp only [whites, whiteAt, a, b]

theorem total_five_step (m : Nat) : total (5 * m + 5) = total (5 * m) + 3 := by
  change total (5 * m) + whites (5 * m) + whites (5 * m + 1) + whites (5 * m + 2) +
    whites (5 * m + 3) + whites (5 * m + 4) = _
  have h0 : whites (5 * m) = whites 0 := by simpa using whites_repeat m 0
  rw [h0, whites_repeat m 1, whites_repeat m 2, whites_repeat m 3, whites_repeat m 4]
  have h := five_phase_sum
  omega

/-- Exactly 3m white cells in these adjacent columns in the first 5m rows, out of 10m cells. -/
theorem exact_pair_count (m : Nat) : total (5 * m) = 3 * m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 5 * (m + 1) = 5 * m + 5 by omega, total_five_step, ih]
    omega

theorem lattice_pair (t : Nat) :
    (if lattice t (-1) then 0 else 1) + (if lattice t 0 then 0 else 1) = whites t := by
  rfl

end PairOrbit15

#print axioms PairOrbit15.finite_update
#print axioms PairOrbit15.lattice_update
#print axioms PairOrbit15.exact_pair_count
#print axioms PairOrbit15.lattice_pair
