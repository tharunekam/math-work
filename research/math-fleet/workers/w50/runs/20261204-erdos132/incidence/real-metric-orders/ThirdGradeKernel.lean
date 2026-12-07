import Mathlib

namespace Erdos132.ThirdGradeKernel

structure Pin where
  horizontal : Int
  radical : Int
deriving DecidableEq, Repr

/-- Squared coordinates are scaled by 4m. The sign of radical keeps the
side of the horizontal anchor line. -/
def matches (m d : Nat) (x y : Pin) : Bool :=
  let k : Int := (x.horizontal-y.horizontal)^2 +
    (x.radical.natAbs : Int) + (y.radical.natAbs : Int) - 4*(m : Int)*(d : Int)
  let z := x.radical*y.radical
  decide (k^2 = 4*(z.natAbs : Int)) &&
    decide ((0 < k ↔ 0 < z) ∧ (k < 0 ↔ z < 0))

def candidates (m : Nat) (allowed : List Nat) : List Pin := do
  let x ← allowed
  let y ← allowed
  let u : Int := (x : Int)-(y : Int)+(m : Int)
  let r : Int := 4*(m : Int)*(x : Int)-u^2
  if r<0 then [] else if r=0 then [⟨u,0⟩] else [⟨u,r⟩,⟨u,-r⟩]

/-- Every subset compatible with all previous pins is visited. After
including a pin, incompatible candidates can be removed immediately. -/
def allExtensions (m target : Nat) (allowed : List Nat) :
    Nat → List Pin → List Pin → Nat → Bool
  | 0, chosen, available, edges => (if target=0 then decide (chosen.length ≤ 4) else decide (edges ≤ chosen.length)) && available.isEmpty
  | fuel+1, chosen, available, edges =>
      (if target=0 then decide (chosen.length ≤ 4) else decide (edges ≤ chosen.length)) &&
        match available with
        | [] => true
        | v::vs =>
            allExtensions m target allowed fuel chosen vs edges &&
            allExtensions m target allowed fuel (v::chosen)
              (vs.filter fun w => allowed.any fun d => matches m d v w)
              (edges+(chosen.filter (matches m target v)).length)

def paletteCheck (palette : List Nat) (target : Nat) : Bool :=
  palette.all fun m =>
    let allowed := palette.filter (fun x => decide (x≤m))
    let pool := candidates m allowed
    allExtensions m target allowed pool.length [⟨0,0⟩,⟨2*(m : Int),0⟩]
      pool (if m=target then 1 else 0)

theorem internal_size : paletteCheck [1,3] 0 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_colors_first : paletteCheck [1,3,4,9] 4 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem two_colors_second : paletteCheck [1,3,7,9] 7 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem three_colors : paletteCheck [1,3,4,7,9] 4 = true := by decide

/-- The signed radical pair test is exact once the two ordinates are real
square roots with the indicated signs. This direction suffices to cover
every genuine Euclidean subset in the finite catalogue. -/
theorem actual_radical {m d u v a b r s : ℝ} (hr : a^2=|r|) (hs : b^2=|s|)
    (sp : 0<a*b ↔ 0<r*s) (sn : a*b<0 ↔ r*s<0)
    (edge : (u-v)^2+(a-b)^2=4*m*d) :
    let k := (u-v)^2+|r|+|s|-4*m*d
    k^2=4*|r*s| ∧ (0<k ↔ 0<r*s) ∧ (k<0 ↔ r*s<0) := by
  dsimp
  have h : (u-v)^2+|r|+|s|-4*m*d = 2*(a*b) := by
    rw [←hr,←hs]
    linear_combination edge
  rw [h,abs_mul,←hr,←hs]
  refine ⟨by ring, ?_, ?_⟩
  · exact (show 0<2*(a*b) ↔ 0<a*b by constructor <;> intro q <;> linarith).trans sp
  · exact (show 2*(a*b)<0 ↔ a*b<0 by constructor <;> intro q <;> linarith).trans sn

#print axioms internal_size
#print axioms two_colors_first
#print axioms two_colors_second
#print axioms three_colors
#print axioms actual_radical

end Erdos132.ThirdGradeKernel
