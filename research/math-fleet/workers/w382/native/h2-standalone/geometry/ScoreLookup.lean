import LocalPlanes
import ScoreRows

namespace Erdos142Interval90.ScoreLookup
open Erdos142Interval90.WindowPlanes Erdos142Interval90.TruthColumns

def get (a : Array Nat) (i fallback : Nat) : Nat := a[i]?.getD fallback

theorem get_map (a : Array Nat) (f : Nat → Nat) (i fallback : Nat) :
    get (a.map f) i (f fallback) = f (get a i fallback) := by
  unfold get
  rw [Array.getElem?_map]
  cases h : a[i]? <;> rfl

def digit (row bits which : Nat) : Nat := (row >>> (bits*which)) % 2^bits

def upper (family slot : Nat) : Nat :=
  digit (get ScoreRows.top (64*family+slot/64) 0) 10 (slot%64)

def score (w family : Nat) : Nat :=
  let h := upper family (w/2048)
  let m := digit (get ScoreRows.middle h 0) 10 ((w/64)%32)
  digit (get ScoreRows.bottom m 0) 4 (w%64)

private def lowPlane (bit row : Nat) : Nat :=
  assemble 1 (fun s => if (digit row 4 s).testBit bit then 1 else 0) 6 0

private theorem lowPlane_at (bit row w : Nat) (small : w < 64) :
    (lowPlane bit row).testBit w = (digit row 4 w).testBit bit := by
  unfold lowPlane
  rw [assemble_at _ _ _ _ _ (by decide) (by simpa using small)]
  cases h : (digit row 4 w).testBit bit <;> simp [h]

private def midPlane (bit : Nat) (low : Array Nat) (row : Nat) : Nat :=
  assemble 64 (fun s => get low (digit row 10 s) (lowPlane bit 0)) 5 0

private theorem midPlane_at (bit row w : Nat) (small : w < 2048) :
    (midPlane bit (ScoreRows.bottom.map (lowPlane bit)) row).testBit w =
      (digit (get ScoreRows.bottom (digit row 10 (w/64)) 0) 4 (w%64)).testBit bit := by
  unfold midPlane
  rw [assemble_at _ _ _ _ _ (by decide) (by simpa using small),Nat.zero_add,get_map,lowPlane_at _ _ _ (by omega)]

def outputPlane (width family bit : Nat) : Nat :=
  let lows := ScoreRows.bottom.map (lowPlane bit)
  let mids := ScoreRows.middle.map (midPlane bit lows)
  assemble 2048 (fun s => get mids (upper family s) (midPlane bit lows 0)) (width-11) 0

theorem outputPlane_at (width family bit w : Nat) (large : 11 ≤ width) (room : w < 2^width) :
    (outputPlane width family bit).testBit w = (score w family).testBit bit := by
  have length : 2048*2^(width-11) = 2^width := by
    change 2^11*2^(width-11) = 2^width
    rw [←Nat.pow_add,show 11+(width-11)=width by omega]
  have divide : (w%2048)/64=(w/64)%32 := inner_slice w 64 32 (by decide) (by decide)
  have mod : (w%2048)%64=w%64 := Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2048)
  unfold outputPlane
  rw [assemble_at _ _ _ _ _ (by decide) (by rwa [length]),Nat.zero_add,get_map,
    midPlane_at _ _ _ (by omega),divide,mod] <;> rfl

theorem result_value (width family w : Nat) (large : 11 ≤ width) (room : w < 2^width) :
    value w (four (outputPlane width family)) = score w family := by
  apply four_value
  · exact Nat.mod_lt _ (by decide : 0 < 16)
  · intro b _
    exact outputPlane_at _ _ _ _ large room

#print axioms result_value
end Erdos142Interval90.ScoreLookup
