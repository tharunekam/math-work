import HighChildrenSound

/-! The complete two-node sibling in the initial five-prime branch. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.InitialChildren
open SevenHigh

theorem five_children : exactCandidates [5, 23, 137, 547] 6 12 [7, 11] = true := by decide +kernel

def elevenAfterFiveCert : SharpCert := .node 18 288 [(17, .node 18 288 [])]
def fiveCert : SharpCert := .node 12 192 [(7, .cut), (11, elevenAfterFiveCert)]

theorem eleven_after_five_checked : SevenHighStrong.sharpCheck [] 16 [11, 5, 23, 137, 547] 12 elevenAfterFiveCert = true := by decide +kernel

theorem five_checked : SevenHighStrong.sharpCheck [([7, 5, 23, 137, 547], 8)] 16 [5, 23, 137, 547] 6 fiveCert = true := by decide +kernel

theorem eleven_after_five_excluded {m : Nat} {P : Finset Nat} (C : Ctx P m) :
    St P [11, 5, 23, 137, 547] [3] 12 → False := by
  refine SevenHighStrong.sharpSound C [] ?_ 16 [11, 5, 23, 137, 547] 12 elevenAfterFiveCert eleven_after_five_checked
  intro X N h
  simp at h

theorem five_extends_seven {m : Nat} {P : Finset Nat} (C : Ctx P m)
    (state : St P [5, 23, 137, 547] [3] 6) : St P [7, 5, 23, 137, 547] [3] 8 := by
  by_contra missing
  refine SevenHighStrong.sharpSound C [([7, 5, 23, 137, 547], 8)] ?_ 16 [5, 23, 137, 547] 6 fiveCert five_checked state
  intro X N h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact missing hs

theorem initial_extends_five_seven {m : Nat} {P : Finset Nat} (C : Ctx P m)
    (state : St P [23, 137, 547] [3] 3) : St P [7, 5, 23, 137, 547] [3] 8 :=
  five_extends_seven C (initial_extends_five C state)

theorem initial_forces_seven {m : Nat} {P : Finset Nat} (C : Ctx P m)
    (state : St P [23, 137, 547] [3] 3) : 7 ∈ P :=
  (initial_extends_five_seven C state).1 7 List.mem_cons_self

end SevenHigh.InitialChildren

#print axioms SevenHigh.InitialChildren.five_children
#print axioms SevenHigh.InitialChildren.eleven_after_five_checked
#print axioms SevenHigh.InitialChildren.five_checked
#print axioms SevenHigh.InitialChildren.eleven_after_five_excluded
#print axioms SevenHigh.InitialChildren.five_extends_seven
#print axioms SevenHigh.InitialChildren.initial_extends_five_seven
#print axioms SevenHigh.InitialChildren.initial_forces_seven
