import SparseCore

namespace Green17Bridge.FrontierSix
open Green17Bridge.Sparse

/-- The original geometric/unit row origins and a checked RUP refutation when every listed
cell is blue. Cell numbers are zero-based, as in the formal bound. -/
structure Ticket where
  need : List Nat
  rows : List Origin
  hints : List Nat

def negative (i : Nat) : Literal Nat := (i, false)

def Ticket.check (t : Ticket) (guard : List (Literal Nat)) : Bool :=
  let cube := guard ++ t.need.map negative
  t.rows.all (Origin.valid cube) &&
    RUP.replay (formula t.rows).clauses [([], t.hints)]

theorem Ticket.hit (t : Ticket) (guard : List (Literal Nat)) (ok : t.check guard = true)
    (f : Nat → Bool) (hs : counterexampleCNF.eval f = true) (hg : MatchesCube f guard) :
    ∃ i ∈ t.need, f i = true := by
  apply Classical.byContradiction
  intro noRed
  have hblue : ∀ i ∈ t.need, f i = false := by
    intro i hi
    cases h : f i with
    | false => rfl
    | true => exact False.elim (noRed ⟨i, hi, h⟩)
  have hm : MatchesCube f (guard ++ t.need.map negative) := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hg l h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact hblue i hi
  have hk := Bool.and_eq_true_iff.mp ok
  exact exclude t.rows (guard ++ t.need.map negative) [([], t.hints)] hk.1 hk.2 f hs hm

inductive PruningTree where
  | leaf (ticket : Ticket)
  | split (cell : Nat) (whenRed whenBlue : PruningTree)

def PruningTree.verified : PruningTree → List (Literal Nat) → Bool
  | .leaf t, guard => t.check guard
  | .split cell yes no, guard =>
    yes.verified ((cell, true) :: guard) && no.verified ((cell, false) :: guard)

def PruningTree.frontier : PruningTree → List (Literal Nat) → List (List (Literal Nat) × List Nat)
  | .leaf t, guard => [(guard, t.need)]
  | .split cell yes no, guard =>
    yes.frontier ((cell, true) :: guard) ++ no.frontier ((cell, false) :: guard)

private theorem extend_guard (f : Nat → Bool) (guard : List (Literal Nat)) (hg : MatchesCube f guard)
    (v : Nat) (b : Bool) (h : f v = b) : MatchesCube f ((v,b) :: guard) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hp
  · exact h
  · exact hg l hp

theorem PruningTree.cover (t : PruningTree) (guard : List (Literal Nat)) (ok : t.verified guard = true)
    (f : Nat → Bool) (hs : counterexampleCNF.eval f = true) (hg : MatchesCube f guard) :
    ∃ pair ∈ t.frontier guard, MatchesCube f pair.1 ∧ ∃ i ∈ pair.2, f i = true := by
  induction t generalizing guard with
  | leaf ticket =>
    exact ⟨(guard,ticket.need), by simp [PruningTree.frontier], hg, ticket.hit guard ok f hs hg⟩
  | split v yes no ihy ihn =>
    have hk := Bool.and_eq_true_iff.mp ok
    cases h : f v with
    | false =>
      obtain ⟨p, hp, hg', hi⟩ := ihn ((v,false)::guard) hk.2 (extend_guard f guard hg v false h)
      exact ⟨p, List.mem_append.mpr (Or.inr hp), hg', hi⟩
    | true =>
      obtain ⟨p, hp, hg', hi⟩ := ihy ((v,true)::guard) hk.1 (extend_guard f guard hg v true h)
      exact ⟨p, List.mem_append.mpr (Or.inl hp), hg', hi⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def guard6 : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, false), (259, true), (246, false), (244, false), (248, false), (252, true), (218, false), (210, true)]

/-- This proved eight-red blocker is already enforced by the first unit of this guard. -/
def eightRedClause : CNF.Clause Nat := [(261, false), (248, false), (229, false), (165, false), (190, false), (203, false), (204, false), (169, false)]

theorem eightRed_on_guard6 (f : Nat → Bool) (hg : MatchesCube f guard6) :
    eightRedClause.eval f = true := by
  apply List.any_eq_true.mpr
  exact ⟨(261, false), by decide +kernel, by simp [hg (261, false) (by decide +kernel)]⟩

def tTTTTT : Ticket :=
  ⟨[220, 230, 234, 242],
   [.red 4 211, .red 6 214, .red 10 210, .red 12 211, .red 14 222, .red 18 221, .red 25 184, .red 26 184, .blue 1 216, .pair 25, .guard (259, true), .guard (246, false), .guard (244, false), .guard (248, false), .guard (252, true), .guard (218, false), .guard (210, true), .guard (184, true), .guard (211, true), .guard (214, true), .guard (221, true), .guard (237, true), .guard (220, false), .guard (230, false), .guard (234, false), .guard (242, false)],
   [18, 19, 20, 21, 22, 23, 24, 25, 26, 1, 16, 15, 5, 4, 10, 2, 17, 3, 7, 8, 11, 6, 13, 12, 14, 9]⟩

theorem checkTTTTT : (tTTTTT).check ((184, true) :: (211, true) :: (214, true) :: (221, true) :: (237, true) :: guard6) = true := by decide +kernel

def tTTTTF : Ticket :=
  ⟨[152, 160, 192, 200],
   [.red 2 208, .red 4 211, .red 10 210, .red 12 211, .red 18 221, .red 18 237, .red 37 176, .red 41 168, .blue 7 144, .pair 66, .guard (264, false), .guard (272, false), .guard (275, true), .guard (259, true), .guard (248, false), .guard (252, true), .guard (210, true), .guard (184, false), .guard (211, true), .guard (214, true), .guard (221, true), .guard (237, true), .guard (152, false), .guard (160, false), .guard (192, false), .guard (200, false)],
   [18, 19, 20, 21, 22, 23, 24, 25, 26, 10, 17, 16, 8, 7, 1, 2, 4, 3, 14, 5, 15, 13, 6, 11, 12, 9]⟩

theorem checkTTTTF : (tTTTTF).check ((184, false) :: (211, true) :: (214, true) :: (221, true) :: (237, true) :: guard6) = true := by decide +kernel

def tTTTFT : Ticket :=
  ⟨[220, 230, 234, 236, 242],
   [.red 5 204, .red 6 214, .red 9 204, .red 10 210, .red 14 222, .red 16 204, .red 18 221, .blue 1 216, .pair 25, .guard (259, true), .guard (246, false), .guard (244, false), .guard (248, false), .guard (252, true), .guard (218, false), .guard (210, true), .guard (204, true), .guard (211, false), .guard (214, true), .guard (221, true), .guard (237, true), .guard (220, false), .guard (230, false), .guard (234, false), .guard (236, false), .guard (242, false)],
   [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 16, 1, 15, 14, 5, 3, 9, 2, 4, 6, 10, 7, 12, 11, 13, 8]⟩

theorem checkTTTFT : (tTTTFT).check ((204, true) :: (211, false) :: (214, true) :: (221, true) :: (237, true) :: guard6) = true := by decide +kernel

def tTTTFF : Ticket :=
  ⟨[162, 197, 225, 239],
   [.red 10 210, .red 15 221, .red 22 214, .red 30 190, .red 37 176, .red 37 183, .red 44 169, .blue 6 162, .guard (267, false), .guard (274, false), .guard (259, true), .guard (246, false), .guard (252, true), .guard (218, false), .guard (210, true), .guard (204, false), .guard (211, false), .guard (214, true), .guard (221, true), .guard (237, true), .guard (162, false), .guard (197, false), .guard (225, false), .guard (239, false)],
   [16, 17, 18, 19, 20, 21, 22, 23, 24, 11, 7, 13, 5, 6, 4, 14, 15, 1, 12, 2, 3, 9, 10, 8]⟩

theorem checkTTTFF : (tTTTFF).check ((204, false) :: (211, false) :: (214, true) :: (221, true) :: (237, true) :: guard6) = true := by decide +kernel

def tTTFTT : Ticket :=
  ⟨[169, 174, 184, 189, 194, 224, 239],
   [.red 0 208, .red 7 221, .red 8 219, .red 12 208, .red 23 204, .red 28 179, .red 37 199, .blue 4 164, .pair 56, .guard (275, true), .guard (244, false), .guard (252, true), .guard (210, true), .guard (228, true), .guard (208, true), .guard (214, false), .guard (221, true), .guard (237, true), .guard (169, false), .guard (174, false), .guard (184, false), .guard (189, false), .guard (194, false), .guard (224, false), .guard (239, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 9, 6, 10, 7, 12, 5, 13, 1, 3, 2, 4, 11, 8]⟩

theorem checkTTFTT : (tTTFTT).check ((228, true) :: (208, true) :: (214, false) :: (221, true) :: (237, true) :: guard6) = true := by decide +kernel

def tTTFTF : Ticket :=
  ⟨[216, 220, 224, 236, 238, 242],
   [.red 1 208, .red 10 210, .red 12 208, .red 14 222, .red 18 221, .red 21 208, .blue 1 212, .pair 25, .guard (259, true), .guard (244, false), .guard (252, true), .guard (218, false), .guard (210, true), .guard (228, false), .guard (208, true), .guard (214, false), .guard (221, true), .guard (237, true), .guard (216, false), .guard (220, false), .guard (224, false), .guard (236, false), .guard (238, false), .guard (242, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 13, 1, 12, 11, 4, 8, 6, 2, 3, 9, 5, 10, 7]⟩

theorem checkTTFTF : (tTTFTF).check ((228, false) :: (208, true) :: (214, false) :: (221, true) :: (237, true) :: guard6) = true := by decide +kernel

def tTTFFT : Ticket :=
  ⟨[193, 198, 213, 223, 228, 233, 238],
   [.red 15 221, .red 15 243, .red 16 203, .blue 4 193, .guard (263, false), .guard (268, false), .guard (273, false), .guard (275, true), .guard (258, false), .guard (259, true), .guard (248, false), .guard (218, false), .guard (220, true), .guard (208, false), .guard (214, false), .guard (221, true), .guard (237, true), .guard (193, false), .guard (198, false), .guard (213, false), .guard (223, false), .guard (228, false), .guard (233, false), .guard (238, false)],
   [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 3, 12, 10, 8, 2, 11, 1, 9, 5, 6, 7, 4]⟩

theorem checkTTFFT : (tTTFFT).check ((220, true) :: (208, false) :: (214, false) :: (221, true) :: (237, true) :: guard6) = true := by decide +kernel

def tTTFFF : Ticket :=
  ⟨[178, 184, 202, 238, 250],
   [.red 10 210, .red 18 237, .red 30 190, .blue 5 178, .pair 25, .pair 40, .guard (262, false), .guard (268, false), .guard (274, false), .guard (275, true), .guard (244, false), .guard (252, true), .guard (210, true), .guard (220, false), .guard (208, false), .guard (214, false), .guard (221, true), .guard (237, true), .guard (178, false), .guard (184, false), .guard (202, false), .guard (238, false), .guard (250, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 12, 3, 6, 5, 13, 1, 11, 10, 2, 7, 8, 9, 4]⟩

theorem checkTTFFF : (tTTFFF).check ((220, false) :: (208, false) :: (214, false) :: (221, true) :: (237, true) :: guard6) = true := by decide +kernel

def tTFTTT : Ticket :=
  ⟨[127, 136, 163, 172, 190, 208, 235],
   [.red 37 199, .red 46 181, .red 57 159, .red 64 145, .blue 8 127, .pair 24, .pair 25, .pair 61, .guard (262, false), .guard (271, false), .guard (275, true), .guard (244, false), .guard (252, true), .guard (210, true), .guard (228, true), .guard (159, true), .guard (216, true), .guard (221, false), .guard (237, true), .guard (127, false), .guard (136, false), .guard (163, false), .guard (172, false), .guard (190, false), .guard (208, false), .guard (235, false)],
   [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 14, 11, 4, 8, 2, 1, 3, 13, 7, 12, 6, 9, 10, 5]⟩

theorem checkTFTTT : (tTFTTT).check ((228, true) :: (159, true) :: (216, true) :: (221, false) :: (237, true) :: guard6) = true := by decide +kernel

def tTFTTF : Ticket :=
  ⟨[193, 203, 208, 223, 233, 238, 253],
   [.red 2 210, .red 15 243, .red 38 159, .blue 4 193, .guard (263, false), .guard (268, false), .guard (273, false), .guard (275, true), .guard (258, false), .guard (259, true), .guard (248, false), .guard (218, false), .guard (210, true), .guard (228, false), .guard (159, true), .guard (216, true), .guard (221, false), .guard (237, true), .guard (193, false), .guard (203, false), .guard (208, false), .guard (223, false), .guard (233, false), .guard (238, false), .guard (253, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 3, 13, 1, 12, 10, 8, 2, 11, 9, 5, 6, 7, 4]⟩

theorem checkTFTTF : (tTFTTF).check ((228, false) :: (159, true) :: (216, true) :: (221, false) :: (237, true) :: guard6) = true := by decide +kernel

def tTFTFT : Ticket :=
  ⟨[143, 151, 167, 175, 191, 223, 239],
   [.red 20 210, .red 21 215, .red 26 183, .red 29 177, .red 37 199, .red 38 177, .blue 7 143, .pair 30, .guard (263, false), .guard (271, false), .guard (275, true), .guard (259, true), .guard (252, true), .guard (210, true), .guard (177, true), .guard (159, false), .guard (216, true), .guard (221, false), .guard (237, true), .guard (143, false), .guard (151, false), .guard (167, false), .guard (175, false), .guard (191, false), .guard (223, false), .guard (239, false)],
   [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 14, 3, 11, 5, 4, 12, 2, 13, 1, 8, 6, 9, 10, 7]⟩

theorem checkTFTFT : (tTFTFT).check ((177, true) :: (159, false) :: (216, true) :: (221, false) :: (237, true) :: guard6) = true := by decide +kernel

def tTFTFF : Ticket :=
  ⟨[132, 141, 150, 186, 249],
   [.red 2 210, .red 5 204, .red 14 222, .red 20 195, .red 20 210, .red 41 168, .blue 8 132, .pair 18, .end276, .guard (267, false), .guard (258, false), .guard (259, true), .guard (252, true), .guard (210, true), .guard (177, false), .guard (159, false), .guard (216, true), .guard (221, false), .guard (237, true), .guard (132, false), .guard (141, false), .guard (150, false), .guard (186, false), .guard (249, false)],
   [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 14, 13, 6, 4, 2, 1, 3, 5, 12, 8, 11, 10, 9, 7]⟩

theorem checkTFTFF : (tTFTFF).check ((177, false) :: (159, false) :: (216, true) :: (221, false) :: (237, true) :: guard6) = true := by decide +kernel

def tTFFTT : Ticket :=
  ⟨[202, 205, 208, 214, 232, 241],
   [.red 0 235, .red 0 236, .red 6 210, .red 12 210, .red 12 211, .red 15 220, .red 22 229, .red 37 199, .blue 2 196, .pair 25, .pair 40, .guard (275, true), .guard (244, false), .guard (252, true), .guard (210, true), .guard (224, true), .guard (236, true), .guard (216, false), .guard (221, false), .guard (237, true), .guard (202, false), .guard (205, false), .guard (208, false), .guard (214, false), .guard (232, false), .guard (241, false)],
   [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 11, 12, 8, 5, 15, 3, 14, 6, 4, 10, 7, 1, 2, 13, 9]⟩

theorem checkTFFTT : (tTFFTT).check ((224, true) :: (236, true) :: (216, false) :: (221, false) :: (237, true) :: guard6) = true := by decide +kernel

def tTFFTF : Ticket :=
  ⟨[214, 217, 219, 225, 227, 228],
   [.red 12 210, .red 14 222, .red 15 220, .red 21 215, .red 22 213, .red 22 229, .blue 0 213, .pair 25, .guard (275, true), .guard (259, true), .guard (252, true), .guard (218, false), .guard (210, true), .guard (224, false), .guard (236, true), .guard (216, false), .guard (221, false), .guard (237, true), .guard (214, false), .guard (217, false), .guard (219, false), .guard (225, false), .guard (227, false), .guard (228, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 10, 5, 4, 12, 11, 3, 2, 13, 1, 8, 9, 6, 7]⟩

theorem checkTFFTF : (tTFFTF).check ((224, false) :: (236, true) :: (216, false) :: (221, false) :: (237, true) :: guard6) = true := by decide +kernel

def tTFFFT : Ticket :=
  ⟨[220, 228, 230, 232, 234, 238, 242],
   [.red 12 211, .red 14 222, .blue 1 216, .pair 18, .pair 25, .guard (259, true), .guard (246, false), .guard (244, false), .guard (248, false), .guard (252, true), .guard (218, false), .guard (211, true), .guard (236, false), .guard (216, false), .guard (221, false), .guard (237, true), .guard (220, false), .guard (228, false), .guard (230, false), .guard (232, false), .guard (234, false), .guard (238, false), .guard (242, false)],
   [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 11, 10, 2, 1, 5, 6, 4, 8, 7, 9, 3]⟩

theorem checkTFFFT : (tTFFFT).check ((211, true) :: (236, false) :: (216, false) :: (221, false) :: (237, true) :: guard6) = true := by decide +kernel

def tTFFFF : Ticket :=
  ⟨[201, 206, 241, 251],
   [.red 18 237, .red 20 210, .blue 4 196, .pair 25, .pair 40, .end276, .guard (261, false), .guard (266, false), .guard (271, false), .guard (275, true), .guard (246, false), .guard (252, true), .guard (210, true), .guard (211, false), .guard (236, false), .guard (216, false), .guard (221, false), .guard (237, true), .guard (201, false), .guard (206, false), .guard (241, false), .guard (251, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 5, 12, 4, 13, 2, 11, 10, 1, 7, 8, 9, 6, 3]⟩

theorem checkTFFFF : (tTFFFF).check ((211, false) :: (236, false) :: (216, false) :: (221, false) :: (237, true) :: guard6) = true := by decide +kernel

def tFTTTT : Ticket :=
  ⟨[224, 228, 232, 242],
   [.red 2 233, .red 5 210, .red 12 226, .red 16 216, .red 17 216, .red 18 201, .red 28 201, .red 36 201, .blue 1 218, .pair 18, .guard (275, true), .guard (259, true), .guard (246, false), .guard (244, false), .guard (248, false), .guard (252, true), .guard (218, false), .guard (210, true), .guard (201, true), .guard (239, true), .guard (216, true), .guard (233, true), .guard (237, false), .guard (224, false), .guard (228, false), .guard (232, false), .guard (242, false)],
   [19, 20, 21, 22, 23, 24, 25, 26, 27, 17, 6, 18, 2, 16, 3, 12, 7, 5, 1, 11, 8, 10, 14, 13, 15, 4, 9]⟩

theorem checkFTTTT : (tFTTTT).check ((201, true) :: (239, true) :: (216, true) :: (233, true) :: (237, false) :: guard6) = true := by decide +kernel

def tFTTTF : Ticket :=
  ⟨[159, 166, 194, 208, 215],
   [.red 2 233, .red 5 210, .red 15 243, .red 16 216, .red 17 239, .red 22 187, .red 22 229, .red 35 180, .red 42 173, .blue 6 159, .guard (264, false), .guard (271, false), .guard (275, true), .guard (259, true), .guard (252, true), .guard (210, true), .guard (201, false), .guard (239, true), .guard (216, true), .guard (233, true), .guard (237, false), .guard (159, false), .guard (166, false), .guard (194, false), .guard (208, false), .guard (215, false)],
   [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 14, 9, 15, 8, 16, 6, 2, 13, 7, 1, 3, 4, 5, 11, 12, 10]⟩

theorem checkFTTTF : (tFTTTF).check ((201, false) :: (239, true) :: (216, true) :: (233, true) :: (237, false) :: guard6) = true := by decide +kernel

def tFTTFT : Ticket :=
  ⟨[220, 224, 228, 232, 236, 238, 242],
   [.red 5 210, .red 10 230, .red 16 216, .red 17 216, .blue 1 218, .pair 18, .pair 25, .guard (259, true), .guard (246, false), .guard (244, false), .guard (248, false), .guard (252, true), .guard (218, false), .guard (210, true), .guard (241, true), .guard (239, false), .guard (216, true), .guard (233, true), .guard (237, false), .guard (220, false), .guard (224, false), .guard (228, false), .guard (232, false), .guard (236, false), .guard (238, false), .guard (242, false)],
   [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 13, 14, 1, 12, 7, 2, 4, 8, 6, 10, 9, 11, 3, 5]⟩

theorem checkFTTFT : (tFTTFT).check ((241, true) :: (239, false) :: (216, true) :: (233, true) :: (237, false) :: guard6) = true := by decide +kernel

def tFTTFF : Ticket :=
  ⟨[235, 236, 238, 242, 249],
   [.red 6 245, .red 15 243, .red 16 216, .red 17 216, .blue 0 234, .pair 18, .pair 30, .guard (275, true), .guard (259, true), .guard (246, false), .guard (244, false), .guard (248, false), .guard (252, true), .guard (241, false), .guard (239, false), .guard (216, true), .guard (233, true), .guard (237, false), .guard (235, false), .guard (236, false), .guard (238, false), .guard (242, false), .guard (249, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 13, 4, 9, 6, 8, 2, 11, 1, 10, 7, 12, 3, 5]⟩

theorem checkFTTFF : (tFTTFF).check ((241, false) :: (239, false) :: (216, true) :: (233, true) :: (237, false) :: guard6) = true := by decide +kernel

def tFTFTT : Ticket :=
  ⟨[160, 174, 181, 202, 223, 251],
   [.red 11 209, .red 12 195, .red 21 208, .red 53 167, .blue 6 160, .pair 44, .guard (265, false), .guard (272, false), .guard (275, true), .guard (258, false), .guard (244, false), .guard (252, true), .guard (208, true), .guard (221, true), .guard (216, false), .guard (233, true), .guard (237, false), .guard (160, false), .guard (174, false), .guard (181, false), .guard (202, false), .guard (223, false), .guard (251, false)],
   [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 9, 4, 6, 2, 1, 12, 3, 11, 10, 7, 8, 5]⟩

theorem checkFTFTT : (tFTFTT).check ((208, true) :: (221, true) :: (216, false) :: (233, true) :: (237, false) :: guard6) = true := by decide +kernel

def tFTFTF : Ticket :=
  ⟨[178, 184, 196, 202, 220, 238, 250],
   [.red 10 210, .red 18 214, .red 22 210, .red 30 190, .blue 5 178, .pair 25, .guard (262, false), .guard (268, false), .guard (274, false), .guard (244, false), .guard (252, true), .guard (210, true), .guard (208, false), .guard (221, true), .guard (216, false), .guard (233, true), .guard (237, false), .guard (178, false), .guard (184, false), .guard (196, false), .guard (202, false), .guard (220, false), .guard (238, false), .guard (250, false)],
   [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 11, 4, 2, 6, 12, 1, 10, 3, 7, 8, 9, 5]⟩

theorem checkFTFTF : (tFTFTF).check ((208, false) :: (221, true) :: (216, false) :: (233, true) :: (237, false) :: guard6) = true := by decide +kernel

def tFTFFT : Ticket :=
  ⟨[177, 183, 195, 201, 213, 219, 225, 249],
   [.red 20 210, .red 21 189, .red 21 211, .red 25 207, .red 31 211, .blue 5 177, .guard (261, false), .guard (267, false), .guard (273, false), .guard (275, true), .guard (259, true), .guard (252, true), .guard (210, true), .guard (211, true), .guard (221, false), .guard (216, false), .guard (233, true), .guard (237, false), .guard (177, false), .guard (183, false), .guard (195, false), .guard (201, false), .guard (213, false), .guard (219, false), .guard (225, false), .guard (249, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 2, 11, 4, 13, 12, 1, 10, 5, 3, 7, 8, 9, 6]⟩

theorem checkFTFFT : (tFTFFT).check ((211, true) :: (221, false) :: (216, false) :: (233, true) :: (237, false) :: guard6) = true := by decide +kernel

def tFTFFF : Ticket :=
  ⟨[196, 201, 206, 236, 241, 251],
   [.red 20 210, .red 22 210, .red 41 191, .blue 4 191, .pair 25, .guard (261, false), .guard (266, false), .guard (271, false), .guard (275, true), .guard (246, false), .guard (252, true), .guard (210, true), .guard (211, false), .guard (221, false), .guard (216, false), .guard (233, true), .guard (237, false), .guard (196, false), .guard (201, false), .guard (206, false), .guard (236, false), .guard (241, false), .guard (251, false)],
   [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 9, 3, 11, 5, 12, 1, 10, 2, 6, 7, 8, 4]⟩

theorem checkFTFFF : (tFTFFF).check ((211, false) :: (221, false) :: (216, false) :: (233, true) :: (237, false) :: guard6) = true := by decide +kernel

def tFFTTT : Ticket :=
  ⟨[221, 222, 225, 228, 234, 235],
   [.red 9 231, .red 10 230, .red 13 213, .red 17 223, .red 18 213, .red 22 213, .red 22 229, .blue 0 221, .pair 25, .pair 26, .guard (275, true), .guard (259, true), .guard (252, true), .guard (251, true), .guard (213, true), .guard (241, true), .guard (233, false), .guard (237, false), .guard (221, false), .guard (222, false), .guard (225, false), .guard (228, false), .guard (234, false), .guard (235, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 12, 4, 10, 13, 9, 3, 11, 7, 2, 1, 5, 6, 8]⟩

theorem checkFFTTT : (tFFTTT).check ((251, true) :: (213, true) :: (241, true) :: (233, false) :: (237, false) :: guard6) = true := by decide +kernel

def tFFTTF : Ticket :=
  ⟨[224, 239, 242, 254, 257, 260],
   [.red 6 245, .red 10 230, .red 13 213, .red 22 213, .blue 2 224, .guard (263, false), .guard (266, false), .guard (269, false), .guard (272, false), .guard (259, true), .guard (248, false), .guard (252, true), .guard (251, false), .guard (213, true), .guard (241, true), .guard (233, false), .guard (237, false), .guard (224, false), .guard (239, false), .guard (242, false), .guard (254, false), .guard (257, false), .guard (260, false)],
   [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 3, 12, 2, 10, 4, 1, 11, 6, 7, 8, 9, 5]⟩

theorem checkFFTTF : (tFFTTF).check ((251, false) :: (213, true) :: (241, true) :: (233, false) :: (237, false) :: guard6) = true := by decide +kernel

def tFFTFT : Ticket :=
  ⟨[132, 150, 159, 177, 186, 195, 222, 249],
   [.red 20 210, .red 41 168, .red 66 141, .blue 8 132, .pair 18, .pair 36, .end276, .guard (267, false), .guard (275, true), .guard (258, false), .guard (259, true), .guard (252, true), .guard (210, true), .guard (208, true), .guard (213, false), .guard (241, true), .guard (233, false), .guard (237, false), .guard (132, false), .guard (150, false), .guard (159, false), .guard (177, false), .guard (186, false), .guard (195, false), .guard (222, false), .guard (249, false)],
   [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 9, 3, 13, 12, 2, 6, 1, 11, 5, 10, 8, 7, 4]⟩

theorem checkFFTFT : (tFFTFT).check ((208, true) :: (213, false) :: (241, true) :: (233, false) :: (237, false) :: guard6) = true := by decide +kernel

def tFFTFF : Ticket :=
  ⟨[193, 198, 203, 228, 238, 253],
   [.red 15 243, .red 17 223, .blue 4 193, .guard (263, false), .guard (268, false), .guard (273, false), .guard (275, true), .guard (258, false), .guard (259, true), .guard (248, false), .guard (218, false), .guard (208, false), .guard (213, false), .guard (241, true), .guard (233, false), .guard (237, false), .guard (193, false), .guard (198, false), .guard (203, false), .guard (228, false), .guard (238, false), .guard (253, false)],
   [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 11, 9, 2, 7, 1, 10, 8, 4, 5, 6, 3]⟩

theorem checkFFTFF : (tFFTFF).check ((208, false) :: (213, false) :: (241, true) :: (233, false) :: (237, false) :: guard6) = true := by decide +kernel

def tFFFTT : Ticket :=
  ⟨[224, 227, 236, 239, 251, 254, 257],
   [.red 4 225, .red 9 225, .red 16 225, .red 24 210, .blue 2 224, .guard (263, false), .guard (266, false), .guard (269, false), .guard (272, false), .guard (259, true), .guard (248, false), .guard (210, true), .guard (235, true), .guard (225, true), .guard (241, false), .guard (233, false), .guard (237, false), .guard (224, false), .guard (227, false), .guard (236, false), .guard (239, false), .guard (251, false), .guard (254, false), .guard (257, false)],
   [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 1, 10, 3, 2, 11, 12, 4, 6, 7, 8, 9, 5]⟩

theorem checkFFFTT : (tFFFTT).check ((235, true) :: (225, true) :: (241, false) :: (233, false) :: (237, false) :: guard6) = true := by decide +kernel

def tFFFTF : Ticket :=
  ⟨[230, 232, 234, 236, 238, 239],
   [.red 6 245, .red 15 243, .red 16 225, .red 20 210, .red 22 229, .blue 0 229, .pair 18, .guard (275, true), .guard (259, true), .guard (244, false), .guard (252, true), .guard (210, true), .guard (235, false), .guard (225, true), .guard (241, false), .guard (233, false), .guard (237, false), .guard (230, false), .guard (232, false), .guard (234, false), .guard (236, false), .guard (238, false), .guard (239, false)],
   [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 11, 8, 5, 12, 4, 9, 7, 3, 2, 10, 1, 6]⟩

theorem checkFFFTF : (tFFFTF).check ((235, false) :: (225, true) :: (241, false) :: (233, false) :: (237, false) :: guard6) = true := by decide +kernel

def tFFFFT : Ticket :=
  ⟨[230, 232, 234, 235, 236, 238, 242],
   [.red 6 245, .red 9 239, .red 15 243, .red 20 210, .red 22 229, .blue 0 229, .pair 18, .guard (275, true), .guard (259, true), .guard (244, false), .guard (252, true), .guard (210, true), .guard (249, true), .guard (225, false), .guard (241, false), .guard (233, false), .guard (237, false), .guard (230, false), .guard (232, false), .guard (234, false), .guard (235, false), .guard (236, false), .guard (238, false), .guard (242, false)],
   [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 11, 8, 5, 12, 4, 9, 2, 7, 3, 10, 1, 6]⟩

theorem checkFFFFT : (tFFFFT).check ((249, true) :: (225, false) :: (241, false) :: (233, false) :: (237, false) :: guard6) = true := by decide +kernel

def tFFFFF : Ticket :=
  ⟨[213, 217, 221, 253, 257],
   [.red 6 245, .red 22 229, .blue 3 213, .end277, .guard (261, false), .guard (265, false), .guard (269, false), .guard (273, false), .guard (275, true), .guard (259, true), .guard (252, true), .guard (249, false), .guard (225, false), .guard (241, false), .guard (233, false), .guard (237, false), .guard (213, false), .guard (217, false), .guard (221, false), .guard (253, false), .guard (257, false)],
   [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 9, 2, 10, 1, 5, 6, 7, 8, 4, 3]⟩

theorem checkFFFFF : (tFFFFF).check ((249, false) :: (225, false) :: (241, false) :: (233, false) :: (237, false) :: guard6) = true := by decide +kernel

def troot : Ticket :=
  ⟨[213, 217, 221, 225, 233, 237, 241, 249, 253, 257],
   [.red 6 245, .red 22 229, .blue 3 213, .end277, .guard (261, false), .guard (265, false), .guard (269, false), .guard (273, false), .guard (275, true), .guard (259, true), .guard (252, true), .guard (213, false), .guard (217, false), .guard (221, false), .guard (225, false), .guard (233, false), .guard (237, false), .guard (241, false), .guard (249, false), .guard (253, false), .guard (257, false)],
   [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 11, 9, 2, 10, 1, 5, 6, 7, 8, 4, 3]⟩

theorem checkroot : (troot).check (guard6) = true := by decide +kernel

def partition6 : PruningTree :=
  .split 237 (.split 221 (.split 214 (.split 211 (.split 184 (.leaf tTTTTT) (.leaf tTTTTF)) (.split 204 (.leaf tTTTFT) (.leaf tTTTFF))) (.split 208 (.split 228 (.leaf tTTFTT) (.leaf tTTFTF)) (.split 220 (.leaf tTTFFT) (.leaf tTTFFF)))) (.split 216 (.split 159 (.split 228 (.leaf tTFTTT) (.leaf tTFTTF)) (.split 177 (.leaf tTFTFT) (.leaf tTFTFF))) (.split 236 (.split 224 (.leaf tTFFTT) (.leaf tTFFTF)) (.split 211 (.leaf tTFFFT) (.leaf tTFFFF))))) (.split 233 (.split 216 (.split 239 (.split 201 (.leaf tFTTTT) (.leaf tFTTTF)) (.split 241 (.leaf tFTTFT) (.leaf tFTTFF))) (.split 221 (.split 208 (.leaf tFTFTT) (.leaf tFTFTF)) (.split 211 (.leaf tFTFFT) (.leaf tFTFFF)))) (.split 241 (.split 213 (.split 251 (.leaf tFFTTT) (.leaf tFFTTF)) (.split 208 (.leaf tFFTFT) (.leaf tFFTFF))) (.split 225 (.split 235 (.leaf tFFFTT) (.leaf tFFFTF)) (.split 249 (.leaf tFFFFT) (.leaf tFFFFF)))))

theorem verify_partition6 : partition6.verified guard6 = true := by
  simp only [partition6, PruningTree.verified, checkTTTTT, checkTTTTF, checkTTTFT, checkTTTFF, checkTTFTT, checkTTFTF, checkTTFFT, checkTTFFF, checkTFTTT, checkTFTTF, checkTFTFT, checkTFTFF, checkTFFTT, checkTFFTF, checkTFFFT, checkTFFFF, checkFTTTT, checkFTTTF, checkFTTFT, checkFTTFF, checkFTFTT, checkFTFTF, checkFTFFT, checkFTFFF, checkFFTTT, checkFFTTF, checkFFTFT, checkFFTFF, checkFFFTT, checkFFFTF, checkFFFFT, checkFFFFF, Bool.and_self]

theorem frontier6_must_hit (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f guard6) : ∃ i ∈ troot.need, f i = true :=
  troot.hit guard6 checkroot f hs hg

theorem frontier6_refined_cover (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f guard6) :
    ∃ pair ∈ partition6.frontier guard6, MatchesCube f pair.1 ∧ ∃ i ∈ pair.2, f i = true :=
  partition6.cover guard6 verify_partition6 f hs hg

#print axioms eightRed_on_guard6
#print axioms frontier6_must_hit
#print axioms frontier6_refined_cover

end Green17Bridge.FrontierSix
