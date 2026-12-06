import EisensteinTernary

namespace Erdos132.EisensteinCrossDiameter

open Erdos132.EisensteinTernary (Site normSq digit)

/-- List one pair for each choice of two distinct list positions, in order. -/
def pairs : List Site → List (Site × Site)
  | [] => []
  | p :: rest => rest.map (fun q => (p, q)) ++ pairs rest

def crossNorms (sites : List Site) : List Int :=
  ((pairs sites).filter (fun e => digit e.1 != digit e.2)).map (fun e => normSq e.1 e.2)

def five : List Site := [(0, 0), (1, 3), (2, 3), (3, 1), (3, 2)]

theorem five_certificate : five.Nodup ∧ five.length = 5 ∧
    (crossNorms five).all (fun d => decide (d ≤ 7)) = true ∧
    ((crossNorms five).filter (fun d => d == 7)).length = 6 := by decide

def excessThree : List Site := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 3), (2, 1), (2, 3), (3, 2), (3, 3)]

theorem excessThree_certificate : excessThree.Nodup ∧ excessThree.length = 9 ∧
    (crossNorms excessThree).all (fun d => decide (d ≤ 7)) = true ∧
    ((crossNorms excessThree).filter (fun d => d == 7)).length = 12 := by decide

end Erdos132.EisensteinCrossDiameter

#print axioms Erdos132.EisensteinCrossDiameter.five_certificate
#print axioms Erdos132.EisensteinCrossDiameter.excessThree_certificate
