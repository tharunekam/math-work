import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.ShellFrequency
set_option maxRecDepth 60000
set_option maxHeartbeats 3000000

abbrev Row := ℚ × ℚ

/-- H is the fixed product of the normalized squared radii; s is the sum offset. -/
def decagonal : List Row :=
  [(4,-1),(4,1),(20,-5),(20,5),(5/4,0)]

def twentyFour : List Row :=
  [(3,0),(3/2,0),(1,0),(3/4,0),(2,-1),(2,1),(6,-3),(6,3)]

def overlapSlopes (rows : List Row) : List ℚ := ((rows.flatMap fun p => rows.flatMap fun q =>
  let x := (p.1-q.1)/(p.2-q.2)
  if p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ 0<x then [x+p.1/x-p.2] else []).eraseDups)

/-- Only the larger of two positive rational roots is needed. -/
def ratioFor (row : Row) (f : ℚ) : List ℚ :=
  let s := f+row.2
  let delta := s*s-4*row.1
  let r := Rat.sqrt delta
  if 0<s ∧ r*r=delta then [((s+r)/2)^2/row.1] else []

def ratios (row : Row) (fs : List ℚ) : List ℚ :=
  (fs.flatMap (ratioFor row)).eraseDups

/-- Every rational solution survives the square-root test with its actual
squared radius ratio. -/
theorem actual_ratio {h s f x y : ℚ} (hy : 0<y) (hxy : y≤x)
    (prod : x*y=h) (sum : x+y=f+s) :
    x/y ∈ ratioFor (h,s) f := by
  have hx : 0 < x := lt_of_lt_of_le hy hxy
  have nz : h ≠ 0 := prod ▸ ne_of_gt (mul_pos hx hy)
  have ss : 0 < f+s := sum ▸ add_pos hx hy
  have diff : (f+s)*(f+s)-4*h = (x-y)*(x-y) := by rw [← sum, ← prod]; ring
  have root : Rat.sqrt ((f+s)*(f+s)-4*h) = x-y := by
    rw [diff, Rat.sqrt_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have eq : (x-y)*(x-y)=(f+s)*(f+s)-4*h := diff.symm
  unfold ratioFor
  simp only [root, eq, ss, and_self, if_true, List.mem_singleton]
  have half : (f+s+(x-y))/2=x := by linarith
  rw [half, ← prod]
  field_simp

def sameSet (a b : List ℚ) : Bool := a.all b.contains && b.all a.contains

theorem decagonal_slopes :
    sameSet (overlapSlopes decagonal) [141/44,4,49/12,31/6] = true := by decide

theorem decagonal_ratios :
    sameSet ((ratios (4,-1) (overlapSlopes decagonal)) ++
      (ratios (4,1) (overlapSlopes decagonal))) [16/9,121/64,4] = true := by decide

theorem no_decagonal_triangle :
    ([16/9,121/64,4] : List ℚ).all (fun x =>
      ([16/9,121/64,4] : List ℚ).all (fun y => !([16/9,121/64,4] : List ℚ).contains (x*y))) = true := by decide

theorem twentyfour_slopes :
    sameSet (overlapSlopes twentyFour) [37/20,2,61/28,34/15,5/2,7/2,4] = true := by decide

theorem twentyfour_ratios :
    sameSet (twentyFour.flatMap fun r => ratios r (overlapSlopes twentyFour))
      [4/3,3,3/2,6,1,25/9,4,25/12,49/12,2,32/25,8,96/49,54/25,8/3] = true := by decide

#print axioms actual_ratio
#print axioms decagonal_slopes
#print axioms decagonal_ratios
#print axioms no_decagonal_triangle
#print axioms twentyfour_slopes
#print axioms twentyfour_ratios
end Erdos132.ShellFrequency
