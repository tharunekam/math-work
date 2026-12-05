import EisensteinTipExtrema

namespace Erdos132.EisensteinSectorCertificate

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open Erdos132.EisensteinExtremalWords Erdos132.EisensteinTipExtrema

def signedDigit (n v : Site) : Site := if 0<polar n v then v else (-v.1,-v.2)

def highTip (n a b : Site) : Site := if polar n a<polar n b then b else a
def lowTip (n a b : Site) : Site := if polar n a<polar n b then a else b

/-- Exposed difference for fixed positive low bit and a prescribed normal. -/
def supported (m : Nat) (n : Site) : Site :=
  let d := (List.range m).foldl (fun acc j =>
    if j=0 then acc else plus acc (signedDigit n (stretch j (1,0)))) (1,0)
  let a := stretch m (point .origin)
  let b := stretch m (point .unit)
  let c := stretch m (point .negativeOmega)
  plus d (minus (highTip n (highTip n a b) c) (lowTip n (lowTip n a b) c))

def normal (i : Nat) : Site := stretch i (4,1)

def winner : Nat → Nat
  | 0 => 11
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 10
  | _ => 0

def sample (r i : Nat) : Site × Site :=
  let x := supported (r+6) (normal i)
  let y := supported (r+12) (normal i)
  (x,minus y x)

def dominates (w i : Site × Site) : Prop :=
  0≤size w.2-size i.2 ∧ 0≤polar w.1 w.2-polar i.1 i.2 ∧ 0<size w.1-size i.1

instance (w i : Site × Site) : Decidable (dominates w i) := by
  unfold dominates
  infer_instance

def rowCheck (r : Nat) : Bool :=
  let w := sample r (winner r)
  (List.range 12).all (fun i => i==winner r || decide (dominates w (sample r i)))

def checkAll : Bool := (List.range 6).all rowCheck

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem certified : checkAll=true := by decide

/-- The sixty-six finite comparisons in the exact-frequency argument. -/
theorem sector_comparison (r i : Nat) (hr : r<6) (hi : i<12) (other : i≠winner r) :
    dominates (sample r (winner r)) (sample r i) := by
  have rows := (List.all_eq_true.mp (show (List.range 6).all rowCheck=true from certified)) r
    (List.mem_range.mpr hr)
  have item := (List.all_eq_true.mp rows) i (List.mem_range.mpr hi)
  simpa [other] using item

def scaled (z : Int) (p : Site) : Site := (z*p.1,z*p.2)

theorem size_line (x v : Site) (z : Int) :
    size (plus x (scaled z v))=size x+z*polar x v+z^2*size v := by
  dsimp [size,normSq,plus,scaled,polar]
  grind

theorem dominates_line {w i : Site × Site} (h : dominates w i) (z : Int) (hz : 0≤z) :
    size (plus i.1 (scaled z i.2)) < size (plus w.1 (scaled z w.2)) := by
  obtain ⟨a,b,c⟩ := h
  have ha := Int.mul_nonneg (Int.sq_nonneg z) a
  have hb := Int.mul_nonneg hz b
  rw [Int.mul_sub] at ha hb
  rw [size_line,size_line]
  omega

/-- Each winning sector stays strictly ahead for all nonnegative integer
values of the geometric-progression parameter. -/
theorem all_parameters (r i : Nat) (hr : r<6) (hi : i<12) (other : i≠winner r)
    (z : Int) (hz : 0≤z) :
    let w := sample r (winner r)
    let p := sample r i
    size (plus p.1 (scaled z p.2))<size (plus w.1 (scaled z w.2)) :=
  dominates_line (sector_comparison r i hr hi other) z hz

end Erdos132.EisensteinSectorCertificate

#print axioms Erdos132.EisensteinSectorCertificate.sector_comparison
#print axioms Erdos132.EisensteinSectorCertificate.all_parameters
