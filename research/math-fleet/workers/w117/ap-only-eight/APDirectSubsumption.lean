import APPlacements
import OriginalBridge
import NegativeClause

/-! The original CNF already contains endpoint pairs that subsume three interior placements. -/

namespace GreenAPDirect
open GreenAPWindow

theorem endpointPair {f : Nat → Bool} (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {a d : Nat} (hd : 0 < d) (last : a+2*d = 278) (h0 : f a = true) (h1 : f (a+d) = true) : False := by
  apply GreenHitting.noTriple_of_cnf hf a d hd
  · simpa only [GreenHitting.extend, if_pos (show a < 278 by omega)] using h0
  · simpa only [GreenHitting.extend, if_pos (show a+d < 278 by omega)] using h1
  · simp [last, GreenHitting.extend]

private theorem row {f : Nat → Bool} (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {r : List Nat} {a d : Nat} (hd : 0 < d) (last : a+2*d = 278)
    (h0 : a ∈ r) (h1 : a+d ∈ r) : ¬ ∀ x ∈ r, f x = true :=
  fun all => endpointPair hf hd last (all a h0) (all (a+d) h1)

def existing : List (List Nat) := [cells28,cells29,cells32]

theorem threeOriginal (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    AllExcluded f existing :=
  ⟨row hf (a := 214) (d := 32) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
   row hf (a := 190) (d := 44) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
   row hf (a := 158) (d := 60) (by decide) (by decide) (by decide +kernel) (by decide +kernel),trivial⟩

theorem signed (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    {r : List Nat} (hr : r ∈ existing) :
    Green17Bridge.CNF.Clause.eval f (r.map (fun x => (x,false))) = true :=
  W117Learned.negativeClause r f (excluded_member (threeOriginal f hf) hr)

end GreenAPDirect
#print axioms GreenAPDirect.endpointPair
#print axioms GreenAPDirect.threeOriginal
#print axioms GreenAPDirect.signed
