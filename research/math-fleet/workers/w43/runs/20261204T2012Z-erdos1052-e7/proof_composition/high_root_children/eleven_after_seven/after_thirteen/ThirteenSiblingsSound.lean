import SevenHighStrong

/-! Complete 29, 31 and 43 sibling certificates following 5, 7, 11 and 13.
The surviving 17 and 19 states are represented by explicit holes. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.ThirteenSiblings
open SevenHigh

def tree0 : SharpCert := .node 128 2048 []
def tree1 : SharpCert := .node 128 2048 [(127, tree0)]
def tree2 : SharpCert := .node 104 1664 [(103, tree1)]
def tree3 : SharpCert := .node 62 992 [(61, tree2)]
def tree4 : SharpCert := .node 62 992 [(47, tree3), (61, tree2)]
def tree5 : SharpCert := .node 62 992 []
def tree6 : SharpCert := .node 62 992 [(61, tree5)]
def tree7 : SharpCert := .node 62 992 [(43, tree4), (47, tree6), (61, tree5)]
def tree8 : SharpCert := .node 44 704 []
def tree9 : SharpCert := .node 44 704 [(31, tree7), (43, tree8)]
def tree10 : SharpCert := .node 192 3072 []
def tree11 : SharpCert := .node 258 4128 []
def tree12 : SharpCert := .node 258 4128 [(191, tree10), (257, tree11)]
def tree13 : SharpCert := .node 158 2528 [(157, tree12)]
def tree14 : SharpCert := .node 128 2048 [(127, tree13)]
def tree15 : SharpCert := .node 128 2048 [(103, tree14), (127, tree0)]
def tree16 : SharpCert := .node 104 1664 []
def tree17 : SharpCert := .node 104 1664 [(79, tree15), (103, tree16)]
def tree18 : SharpCert := .node 104 1664 [(103, tree16)]
def tree19 : SharpCert := .node 80 1280 [(59, tree6), (61, tree17), (79, tree18)]
def tree20 : SharpCert := .node 80 1280 []
def tree21 : SharpCert := .node 80 1280 [(79, tree20)]
def tree22 : SharpCert := .node 80 1280 [(71, tree21), (79, tree18)]
def tree23 : SharpCert := .node 72 1152 []
def tree24 : SharpCert := .node 72 1152 [(47, tree19), (59, tree6), (61, tree22), (71, tree23)]
def tree25 : SharpCert := .node 60 960 []
def tree26 : SharpCert := .node 104 1664 [(79, tree18), (103, tree16)]
def tree27 : SharpCert := .node 62 992 [(59, tree25), (61, tree26)]
def tree28 : SharpCert := .node 72 1152 [(71, tree23)]
def tree29 : SharpCert := .node 62 992 [(43, tree24), (47, tree27), (59, tree25), (61, tree28)]
def tree30 : SharpCert := .node 48 768 []
def tree31 : SharpCert := .node 48 768 [(47, tree30)]
def tree32 : SharpCert := .node 44 704 [(17, .cut), (19, .cut), (29, tree9), (31, tree29), (43, tree31)]

theorem checked : SevenHighStrong.sharpCheck [([17, 13, 11, 7, 5, 23, 137, 547], 18), ([19, 13, 11, 7, 5, 23, 137, 547], 20)] 64 [13, 11, 7, 5, 23, 137, 547] 14 tree32 = true := by decide +kernel

theorem residual {m : Nat} {P : Finset Nat} (C : Ctx P m) (s : St P [13, 11, 7, 5, 23, 137, 547] [3] 14) :
    St P [17, 13, 11, 7, 5, 23, 137, 547] [3] 18 ∨ St P [19, 13, 11, 7, 5, 23, 137, 547] [3] 20 := by
  by_contra missing
  refine SevenHighStrong.sharpSound C [([17, 13, 11, 7, 5, 23, 137, 547], 18), ([19, 13, 11, 7, 5, 23, 137, 547], 20)] ?_ 64 [13, 11, 7, 5, 23, 137, 547] 14 tree32 checked s
  intro X N h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h
  · rcases h with ⟨rfl, rfl⟩
    exact missing (Or.inl hs)
  · rcases h with ⟨rfl, rfl⟩
    exact missing (Or.inr hs)

end SevenHigh.ThirteenSiblings

#print axioms SevenHigh.ThirteenSiblings.checked
#print axioms SevenHigh.ThirteenSiblings.residual
