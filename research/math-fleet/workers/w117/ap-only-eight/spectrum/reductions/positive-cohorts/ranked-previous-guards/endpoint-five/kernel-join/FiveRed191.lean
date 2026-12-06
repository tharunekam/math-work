import KernelBridge

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace W117Five191
open Green17Bridge

private theorem apMem (m : Nat) (b : Bool) (a d : Nat) (hd : 0 < d)
    (fitD : d ≤ 277 / m) (fitA : a < 278 - m*d) :
    apClause m b a d ∈ apClauses m b := by
  have eqd : d - 1 + 1 = d := by omega
  apply List.mem_flatMap.mpr
  refine ⟨d-1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  exact ⟨a, List.mem_range.mpr (by simpa only [eqd] using fitA), by simp only [eqd]⟩

private theorem pairMem (d : Nat) (lo : 0 < d) (hi : d ≤ 139) :
    pairClause d ∈ pairClauses := by
  have eqd : d - 1 + 1 = d := by omega
  exact List.mem_map.mpr ⟨d-1, List.mem_range.mpr (by omega), by simp only [eqd]⟩

def sourceRows : List (CNF.Clause Nat) := [
  [(225, false), (227, false), (229, false)],
  [(217, false), (223, false), (229, false)],
  [(211, false), (220, false), (229, false)],
  [(190, false), (201, false), (212, false)],
  [(226, false), (237, false), (248, false)],
  [(190, false), (203, false), (216, false)],
  [(235, false), (248, false), (261, false)],
  [(190, false), (205, false), (220, false)],
  [(199, false), (214, false), (229, false)],
  [(190, false), (206, false), (222, false)],
  [(195, false), (212, false), (229, false)],
  [(225, false), (243, false), (261, false)],
  [(210, false), (229, false), (248, false)],
  [(229, false), (248, false), (267, false)],
  [(204, false), (226, false), (248, false)],
  [(217, false), (239, false), (261, false)],
  [(225, false), (248, false), (271, false)],
  [(165, false), (190, false), (215, false)],
  [(190, false), (219, false), (248, false)],
  [(197, false), (229, false), (261, false)],
  [(165, false), (213, false), (261, false)],
  [(203, true), (204, true), (205, true), (206, true), (207, true), (208, true), (209, true), (210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true)],
  [(204, true), (205, true), (206, true), (207, true), (208, true), (209, true), (210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true), (220, true)],
  [(205, true), (206, true), (207, true), (208, true), (209, true), (210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true), (220, true), (221, true)],
  [(210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true), (220, true), (221, true), (222, true), (223, true), (224, true), (225, true), (226, true)],
  [(212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true), (220, true), (221, true), (222, true), (223, true), (224, true), (225, true), (226, true), (227, true), (228, true)],
  [(193, true), (195, true), (197, true), (199, true), (201, true), (203, true), (205, true), (207, true), (209, true), (211, true), (213, true), (215, true), (217, true), (219, true), (221, true), (223, true), (225, true)],
  [(204, true), (207, true), (210, true), (213, true), (216, true), (219, true), (222, true), (225, true), (228, true), (231, true), (234, true), (237, true), (240, true), (243, true), (246, true), (249, true), (252, true)],
  [(203, true), (207, true), (211, true), (215, true), (219, true), (223, true), (227, true), (231, true), (235, true), (239, true), (243, true), (247, true), (251, true), (255, true), (259, true), (263, true), (267, true)],
  [(207, true), (211, true), (215, true), (219, true), (223, true), (227, true), (231, true), (235, true), (239, true), (243, true), (247, true), (251, true), (255, true), (259, true), (263, true), (267, true), (271, true)],
  [(248, false), (263, false)],
  [(226, false), (252, false)],
  [(218, false), (248, false)],
  [(190, false), (234, false)]
]

def certifiedRows : List (CNF.Clause Nat) := [
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, true), (214, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, true), (214, true), (223, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, true), (214, true), (223, true), (224, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, true), (214, true), (223, true), (224, true), (227, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, true), (214, true), (223, true), (224, true), (227, true), (228, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, true), (214, true), (223, true), (224, true), (227, true), (228, true), (212, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, true), (214, true), (223, true), (224, true), (227, true), (228, true), (212, true), (222, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false), (217, true), (221, true), (214, true), (223, true), (224, true), (227, true), (228, true), (212, true), (222, true), (216, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, false), (193, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, false), (193, true), (199, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, false), (193, true), (199, true), (203, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, false), (193, true), (199, true), (203, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, false), (193, true), (199, true), (203, true), (207, true), (209, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, false), (193, true), (199, true), (203, true), (207, true), (209, true), (205, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, false), (193, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, false), (193, true), (201, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, false), (193, true), (201, true), (203, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, false), (193, true), (201, true), (203, true), (195, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, false), (193, true), (201, true), (203, true), (195, true), (209, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, false), (193, true), (201, true), (203, true), (195, true), (209, true), (205, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, false), (193, true), (201, true), (203, true), (195, true), (209, true), (205, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, false), (193, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, false), (193, true), (199, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, false), (193, true), (199, true), (195, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, false), (193, true), (199, true), (195, true), (201, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, false), (193, true), (199, true), (195, true), (201, true), (205, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, false), (193, true), (199, true), (195, true), (201, true), (205, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, false), (193, true), (199, true), (195, true), (201, true), (205, true), (207, true), (209, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, true), (247, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, true), (247, true), (227, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, true), (247, true), (227, true), (203, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, true), (247, true), (227, true), (203, true), (251, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, true), (247, true), (227, true), (203, true), (251, true), (259, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, true), (247, true), (227, true), (203, true), (251, true), (259, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, true), (247, true), (227, true), (203, true), (251, true), (259, true), (207, true), (243, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false), (231, true), (247, true), (227, true), (203, true), (251, true), (259, true), (207, true), (243, true), (255, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, true), (212, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, true), (212, true), (203, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, true), (212, true), (203, true), (206, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, true), (212, true), (203, true), (206, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, true), (212, true), (203, true), (206, true), (207, true), (216, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, true), (212, true), (203, true), (206, true), (207, true), (216, true), (204, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, true), (212, true), (203, true), (206, true), (207, true), (216, true), (204, true), (209, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false), (208, true), (212, true), (203, true), (206, true), (207, true), (216, true), (204, true), (209, true), (214, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, true), (206, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, true), (206, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, true), (206, true), (207, true), (212, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, true), (206, true), (207, true), (212, true), (214, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, true), (206, true), (207, true), (212, true), (214, true), (204, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, true), (206, true), (207, true), (212, true), (214, true), (204, true), (209, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, true), (206, true), (207, true), (212, true), (214, true), (204, true), (209, true), (205, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false), (208, true), (206, true), (207, true), (212, true), (214, true), (204, true), (209, true), (205, true), (216, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, true), (222, false), (208, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, true), (222, false), (208, true), (205, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, true), (222, false), (208, true), (205, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, true), (222, false), (208, true), (205, true), (207, true), (209, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false), (208, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false), (208, true), (206, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false), (208, true), (206, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false), (208, true), (206, true), (207, true), (209, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false), (208, true), (206, true), (207, true), (209, true), (214, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false), (208, true), (206, true), (207, true), (209, true), (214, true), (205, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false), (208, true), (206, true), (207, true), (209, true), (214, true), (205, true), (216, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false), (208, true), (206, true), (207, true), (209, true), (214, true), (205, true), (216, true), (212, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, true), (211, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, true), (211, true), (223, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, true), (211, true), (223, true), (231, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, true), (211, true), (223, true), (231, true), (251, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, true), (211, true), (223, true), (231, true), (251, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, true), (211, true), (223, true), (231, true), (251, true), (207, true), (239, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, true), (211, true), (223, true), (231, true), (251, true), (207, true), (239, true), (255, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, false), (247, true), (211, true), (223, true), (231, true), (251, true), (207, true), (239, true), (255, true), (259, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, true), (249, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, true), (249, true), (207, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, true), (249, true), (207, true), (222, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, true), (249, true), (207, true), (222, true), (216, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, true), (249, true), (207, true), (222, true), (216, true), (228, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, true), (249, true), (207, true), (222, true), (216, true), (228, true), (246, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, true), (249, true), (207, true), (222, true), (216, true), (228, true), (246, true), (240, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false), (231, true), (249, true), (207, true), (222, true), (216, true), (228, true), (246, true), (240, true), (243, false)]
]

def redUnits : List (CNF.Clause Nat) := [
  [(261, true)],
  [(248, true)],
  [(229, true)],
  [(165, true)],
  [(190, true)]
]

private theorem sourceModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ sourceRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [sourceRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 225 2).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 225 2 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 217 6).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 217 6 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 211 9).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 211 9 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 190 11).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 190 11 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 226 11).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 226 11 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 190 13).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 190 13 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 235 13).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 235 13 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 190 15).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 190 15 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 199 15).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 199 15 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 190 16).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 190 16 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 195 17).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 195 17 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 225 18).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 225 18 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 210 19).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 210 19 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 229 19).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 229 19 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 204 22).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 204 22 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 217 22).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 217 22 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 225 23).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 225 23 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 165 25).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 165 25 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 190 29).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 190 29 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 197 32).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 197 32 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 165 48).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 165 48 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 203 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 203 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 204 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 204 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 205 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 205 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 210 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 210 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 212 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 212 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 193 2).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 193 2 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 204 3).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 204 3 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 203 4).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 203 4 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 207 4).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 207 4 (by decide) (by decide) (by decide))))
  · change (pairClause 15).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 15 (by decide) (by decide)))))
  · change (pairClause 26).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 26 (by decide) (by decide)))))
  · change (pairClause 30).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 30 (by decide) (by decide)))))
  · change (pairClause 44).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 44 (by decide) (by decide)))))

def localFormula : CNF Nat := ⟨(sourceRows ++ (certifiedRows ++ redUnits)).toArray⟩

def steps : List RUP.Step := [
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, false)], [13, 21, 19, 34, 5, 15, 32, 114, 115, 116, 117, 118, 119, 120, 121, 28, 122]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, false)], [33, 13, 21, 18, 19, 84, 85, 86, 87, 88, 89, 90, 91, 23, 92]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, false)], [20, 21, 18, 19, 6, 59, 60, 61, 62, 63, 64, 27, 65]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, false)], [7, 31, 14, 18, 19, 1, 12, 17, 105, 106, 107, 108, 109, 110, 111, 112, 30, 113]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, false)], [33, 13, 21, 18, 19, 8, 75, 76, 77, 78, 79, 80, 81, 82, 22, 83]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, false)], [20, 21, 18, 19, 9, 52, 53, 54, 55, 56, 57, 27, 58]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, false)], [7, 31, 14, 18, 19, 2, 16, 66, 67, 68, 69, 70, 71, 72, 73, 29, 74]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, false)], [20, 21, 18, 19, 4, 11, 46, 47, 48, 49, 50, 27, 51]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, false)], [33, 21, 18, 19, 3, 36, 37, 38, 39, 40, 41, 42, 43, 44, 26, 45]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, false)], [33, 13, 21, 18, 19, 97, 98, 99, 100, 101, 102, 103, 24, 104]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (225, true), (226, true), (211, true), (217, true), (220, true), (221, true), (223, true), (212, true), (224, true), (214, true), (216, true), (222, false)], [33, 13, 21, 18, 19, 10, 93, 94, 95, 24, 96]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false)], [33, 13, 21, 18, 19, 131, 128, 136, 134, 132, 129, 137, 135, 35, 133, 130, 25, 138]),
  ([], [123, 124, 125, 126, 127, 139])
]

private theorem checked : RUP.replay localFormula.clauses steps = true := by decide +kernel

theorem fiveRed (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (cert : ∀ c ∈ certifiedRows, c.eval f = true)
    (reds : ∀ i ∈ ([261,248,229,165,190] : List Nat), f i = true) : False := by
  have hno := RUP.sound localFormula steps checked f
  have yes : localFormula.eval f = true := by
    rw [CNF.eval, localFormula, List.all_toArray, List.all_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with src | more
    · exact sourceModels f hf c src
    rcases List.mem_append.mp more with proved | unit
    · exact cert c proved
    simp only [redUnits, List.mem_cons, List.not_mem_nil, or_false] at unit
    rcases unit with rfl | rfl | rfl | rfl | rfl
    · simp [reds 261 (by decide)]
    · simp [reds 248 (by decide)]
    · simp [reds 229 (by decide)]
    · simp [reds 165 (by decide)]
    · simp [reds 190 (by decide)]
  rw [yes] at hno
  cases hno

end W117Five191
#print axioms W117Five191.fiveRed
