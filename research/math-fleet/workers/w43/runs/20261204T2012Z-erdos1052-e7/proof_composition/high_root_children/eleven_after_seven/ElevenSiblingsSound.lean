import SevenHighStrong

/-! Complete 19, 29 and 31 sibling certificates after the initial 5, 7 and 11.
The surviving 13 and 17 states are represented by explicit holes. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
namespace SevenHigh.ElevenSiblings
open SevenHigh

def tree0 : SharpCert := .node 152 2432 []
def tree1 : SharpCert := .node 128 2048 [(127, tree0)]
def tree2 : SharpCert := .node 74 1184 [(73, tree1)]
def tree3 : SharpCert := .node 74 1184 []
def tree4 : SharpCert := .node 74 1184 [(61, tree2), (73, tree3)]
def tree5 : SharpCert := .node 128 2048 []
def tree6 : SharpCert := .node 128 2048 [(127, tree5)]
def tree7 : SharpCert := .node 74 1184 [(73, tree6)]
def tree8 : SharpCert := .node 62 992 [(47, tree4), (61, tree7)]
def tree9 : SharpCert := .node 74 1184 [(73, tree3)]
def tree10 : SharpCert := .node 62 992 [(61, tree9)]
def tree11 : SharpCert := .node 62 992 []
def tree12 : SharpCert := .node 62 992 [(43, tree8), (47, tree10), (61, tree11)]
def tree13 : SharpCert := .node 84 1344 []
def tree14 : SharpCert := .node 128 2048 [(83, tree13), (127, tree5)]
def tree15 : SharpCert := .node 84 1344 [(73, tree14), (83, tree13)]
def tree16 : SharpCert := .node 84 1344 [(83, tree13)]
def tree17 : SharpCert := .node 74 1184 [(61, tree15), (73, tree16)]
def tree18 : SharpCert := .node 72 1152 []
def tree19 : SharpCert := .node 74 1184 [(71, tree18), (73, tree3)]
def tree20 : SharpCert := .node 72 1152 [(47, tree17), (61, tree19), (71, tree18)]
def tree21 : SharpCert := .node 74 1184 [(73, tree16)]
def tree22 : SharpCert := .node 62 992 [(61, tree21)]
def tree23 : SharpCert := .node 72 1152 [(71, tree18)]
def tree24 : SharpCert := .node 72 1152 [(41, tree12), (43, tree20), (47, tree22), (61, tree23), (71, tree18)]
def tree25 : SharpCert := .node 48 768 []
def tree26 : SharpCert := .node 48 768 [(47, tree25)]
def tree27 : SharpCert := .node 44 704 [(43, tree26)]
def tree28 : SharpCert := .node 62 992 [(61, tree11)]
def tree29 : SharpCert := .node 62 992 [(47, tree28), (61, tree23)]
def tree30 : SharpCert := .node 48 768 [(37, tree24), (41, tree27), (43, tree29), (47, tree25)]
def tree31 : SharpCert := .node 44 704 []
def tree32 : SharpCert := .node 44 704 [(43, tree31)]
def tree33 : SharpCert := .node 44 704 [(41, tree32), (43, tree26)]
def tree34 : SharpCert := .node 42 672 []
def tree35 : SharpCert := .node 42 672 [(31, tree30), (37, tree33), (41, tree34)]
def tree36 : SharpCert := .node 42 672 [(41, tree34)]
def tree37 : SharpCert := .node 32 512 [(31, tree36)]
def tree38 : SharpCert := .node 44 704 [(41, tree34), (43, tree31)]
def tree39 : SharpCert := .node 32 512 [(13, .cut), (17, .cut), (19, tree35), (29, tree37), (31, tree38)]

theorem checked : SevenHighStrong.sharpCheck [([13, 11, 7, 5, 23, 137, 547], 14), ([17, 11, 7, 5, 23, 137, 547], 18)] 64 [11, 7, 5, 23, 137, 547] 12 tree39 = true := by decide +kernel

theorem residual {m : Nat} {P : Finset Nat} (C : Ctx P m) (s : St P [11, 7, 5, 23, 137, 547] [3] 12) :
    St P [13, 11, 7, 5, 23, 137, 547] [3] 14 ∨ St P [17, 11, 7, 5, 23, 137, 547] [3] 18 := by
  by_contra missing
  refine SevenHighStrong.sharpSound C [([13, 11, 7, 5, 23, 137, 547], 14), ([17, 11, 7, 5, 23, 137, 547], 18)] ?_ 64 [11, 7, 5, 23, 137, 547] 12 tree39 checked s
  intro X N h hs
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h
  · rcases h with ⟨rfl, rfl⟩
    exact missing (Or.inl hs)
  · rcases h with ⟨rfl, rfl⟩
    exact missing (Or.inr hs)

end SevenHigh.ElevenSiblings

#print axioms SevenHigh.ElevenSiblings.checked
#print axioms SevenHigh.ElevenSiblings.residual
