import Init

namespace W101.Stripes

/-- Alternating column or row charge of one unit cell. -/
def phase (x : Nat) : Int := if x % 2 = 0 then 1 else -1

def line (x : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => line x n + phase (x + n)

theorem line_value (x n : Nat) :
    line x n = if n % 2 = 0 then 0 else phase x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line, ih]
    by_cases hn : n % 2 = 0
    · have hs : (n+1) % 2 ≠ 0 := by omega
      have he : (x+n) % 2 = x % 2 := by omega
      simp [hn, hs, phase, he]
    · have hs : (n+1) % 2 = 0 := by omega
      by_cases hx : x % 2 = 0
      · have he : (x+n) % 2 ≠ 0 := by omega
        simp [hn, hs, phase, hx, he]
      · have he : (x+n) % 2 = 0 := by omega
        simp [hn, hs, phase, hx, he]

structure Tile where
  label : Nat
  x : Nat
  y : Nat
  rotated : Bool

def Tile.width (a : Tile) := if a.rotated then a.label + 1 else a.label
def Tile.height (a : Tile) := if a.rotated then a.label else a.label + 1
def Tile.columns (a : Tile) : Int := (a.height : Int) * line a.x a.width
def Tile.rows (a : Tile) : Int := (a.width : Int) * line a.y a.height
def evenSide (k : Nat) : Int := if k % 2 = 0 then (k : Int) else (k + 1 : Nat)

def EitherSign (v e : Int) : Prop := v = e ∨ v = -e

/-- An oblong has an even side in precisely one direction. Its two stripe
charges, added or subtracted, are both signed copies of that side. -/
theorem tile_charges (a : Tile) :
    EitherSign (a.columns + a.rows) (evenSide a.label) ∧
    EitherSign (a.columns - a.rows) (evenSide a.label) := by
  rcases a with ⟨k,x,y,rotated⟩
  cases rotated <;> by_cases h : k % 2 = 0
  all_goals
    have hp : (k+1) % 2 = if k % 2 = 0 then 1 else 0 := by split <;> omega
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;>
      simp [Tile.columns, Tile.rows, Tile.width, Tile.height, line_value,
        evenSide, EitherSign, phase, h, hp, hx, hy] <;> omega

inductive SignedSum : List Int → Int → Prop
  | nil : SignedSum [] 0
  | plus {xs v} (e : Int) : SignedSum xs v → SignedSum (e :: xs) (e + v)
  | minus {xs v} (e : Int) : SignedSum xs v → SignedSum (e :: xs) (-e + v)

def chargeSum (f : Tile → Int) : List Tile → Int
  | [] => 0
  | a :: rest => f a + chargeSum f rest

private theorem signed_total (f : Tile → Int)
    (hf : ∀ a, EitherSign (f a) (evenSide a.label)) (tiles : List Tile) :
    SignedSum (tiles.map fun a => evenSide a.label) (chargeSum f tiles) := by
  induction tiles with
  | nil => exact SignedSum.nil
  | cons a rest ih =>
    simp only [List.map_cons, chargeSum]
    rcases hf a with h | h
    · rw [h]
      exact SignedSum.plus _ ih
    · rw [h]
      exact SignedSum.minus _ ih

/-- Necessary signed subset-sum constraints for the portion covered by any
list of rectangular oblongs, irrespective of the coordinates and orientations. -/
theorem two_signed_sums (tiles : List Tile) :
    SignedSum (tiles.map fun a => evenSide a.label)
      (chargeSum (fun a => a.columns + a.rows) tiles) ∧
    SignedSum (tiles.map fun a => evenSide a.label)
      (chargeSum (fun a => a.columns - a.rows) tiles) :=
  ⟨signed_total _ (fun a => (tile_charges a).1) tiles,
   signed_total _ (fun a => (tile_charges a).2) tiles⟩

#print axioms tile_charges
#print axioms two_signed_sums
end W101.Stripes
