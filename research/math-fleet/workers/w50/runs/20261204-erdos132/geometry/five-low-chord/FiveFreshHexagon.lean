import Mathlib

namespace Erdos132.FiveFreshHexagon

abbrev Site := ℤ × ℤ
def pins : List Site := [(3,3),(-3,3),(-6,0),(-3,-3),(3,-3)]
def extra : List Site := [(0,0),(6,0),(0,-4),(-9,1),(-6,-2),(-3,1),(3,-1),(3,1),
  (0,2),(0,4),(6,2),(6,-2),(-3,-1),(-6,2),(0,-2),(-9,-1)]
def palette : List ℤ := [12,36,48,84,108,144,156,192]
def distSq (p q : Site) : ℤ := (p.1-q.1)^2+3*(p.2-q.2)^2
def scale36 (p : Site) : Site := (36*p.1,36*p.2)
def reconstruct (a b c : ℤ) : Site := (3*(b-a),2*(c-a)-3*(b-a))

/-- For the first three marked vertices, the proposed integer reconstruction
agrees with the real coordinates multiplied by exactly 36. -/
theorem real_reconstruction {x y a b c : ℝ}
    (ha : (x-3)^2+3*(y-3)^2=a)
    (hb : (x+3)^2+3*(y-3)^2=b)
    (hc : (x+6)^2+3*y^2=c) :
    36*x=3*(b-a) ∧ 36*y=2*(c-a)-3*(b-a) := by
  constructor
  · linear_combination 3*hb-3*ha
  · linear_combination 2*hc-3*hb+ha

def allowed (p : Site) : Bool :=
  pins.all fun q => (palette.map (fun l => 36^2*l)).contains (distSq p (scale36 q))

def candidatesCovered : Bool := palette.all fun a => palette.all fun b => palette.all fun c =>
  let p := reconstruct a b c
  !allowed p || (extra.map scale36).contains p

def distances : List Site → List ℤ
  | [] => []
  | x::xs => (xs.map (distSq x)) ++ distances xs

def goodLarge (xs : List Site) : Bool := Id.run do
  let board := pins ++ xs
  let ds := distances board
  if !ds.all (fun h => palette.contains h) then return true
  let m := palette.map fun h => ds.count h
  return m.all (fun k => 0 < k) &&
    4 ≤ (m.filter (fun k => k ≤ board.length)).length &&
    2 ≤ (m.filter (fun k => k ≤ 9)).length && board.length ≤ 19

/-- Omitting at most four of the sixteen candidates covers all orders ≥17. -/
def largeSubsets : Nat → List Site → List Site → Bool
  | _, [], chosen => goodLarge chosen
  | 0, rest, chosen => goodLarge (chosen ++ rest)
  | n+1, p::ps, chosen =>
      largeSubsets (n+1) ps (p::chosen) && largeSubsets n ps chosen
termination_by _ rest _ => rest.length

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem exact_candidate_cover : candidatesCovered = true := by decide +kernel

theorem global_pair_multiplicities : largeSubsets 4 extra [] = true := by decide +kernel

#print axioms real_reconstruction
#print axioms exact_candidate_cover
#print axioms global_pair_multiplicities
end Erdos132.FiveFreshHexagon
