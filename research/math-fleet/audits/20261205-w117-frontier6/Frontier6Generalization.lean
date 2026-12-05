import SparseCore

namespace Green17Bridge.FrontierSix.Reduced
open Green17Bridge.Sparse

def inverse (l : Literal Nat) : Literal Nat := (l.1, !l.2)

def validRows (guard : List (Literal Nat)) (l : Literal Nat) (rows : List Origin) : Bool :=
  rows.all (Origin.valid (inverse l :: guard)) &&
    RUP.replay (formula rows).clauses [([], (List.range rows.length).map (fun n => n + 1))]

theorem consequence (guard : List (Literal Nat)) (l : Literal Nat) (rows : List Origin)
    (checked : validRows guard l rows = true) (f : Nat → Bool)
    (hs : counterexampleCNF.eval f = true) (hg : MatchesCube f guard) : f l.1 = l.2 := by
  apply Classical.byContradiction
  intro different
  have hne : f l.1 = !l.2 := by
    cases hx : f l.1 <;> cases hy : l.2 <;> simp_all
  have hmatch : MatchesCube f (inverse l :: guard) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | old
    · exact hne
    · exact hg a old
  have h := Bool.and_eq_true_iff.mp checked
  exact exclude rows (inverse l :: guard) [([], (List.range rows.length).map (fun n => n + 1))]
    h.1 h.2 f hs hmatch

abbrev Ticket := Literal Nat × List Origin

def validCover (full guard : List (Literal Nat)) (tickets : List Ticket) : Bool :=
  full.all (fun l => guard.contains l || tickets.any (fun t => t.1 == l && validRows guard t.1 t.2))

theorem extend (full guard : List (Literal Nat)) (tickets : List Ticket)
    (checked : validCover full guard tickets = true) (f : Nat → Bool)
    (hs : counterexampleCNF.eval f = true) (hg : MatchesCube f guard) : MatchesCube f full := by
  intro l hl
  have hp := List.all_eq_true.mp checked l hl
  rcases Bool.or_eq_true_iff.mp hp with inside | proof
  · apply hg
    simpa using inside
  · obtain ⟨t, _, h⟩ := List.any_eq_true.mp proof
    obtain ⟨he, hr⟩ := Bool.and_eq_true_iff.mp h
    have eq : t.1 = l := by simpa using he
    simpa only [eq] using consequence guard t.1 t.2 hr f hs hg

set_option maxRecDepth 100000
set_option maxHeartbeats 0


def parentFull : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, false), (259, true), (246, false), (244, false), (248, false), (252, true), (218, false), (210, true)]

def parentGuard : List (Literal Nat) := [(261, false), (262, false), (263, false), (264, false), (268, false), (269, false), (270, false), (271, false), (273, false), (274, false), (275, true), (258, false), (259, true), (246, false), (248, false), (252, true), (218, false), (210, true)]

private def parentTickets : List Ticket := [((265, false), [.guard (252, true), .guard (265, true), .pair 12]), ((266, false), [.guard (252, true), .guard (259, true), .guard (266, true), .red 6 252]), ((267, false), [.guard (259, true), .guard (267, true), .guard (275, true), .red 7 259]), ((272, false), [.guard (272, true), .guard (275, true), .pair 2]), ((244, false), [.guard (210, true), .guard (244, true), .pair 33])]

theorem parent_guard_implies_original (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f parentGuard) : MatchesCube f parentFull :=
  extend parentFull parentGuard parentTickets (by decide +kernel) f hs hg
#print axioms parent_guard_implies_original

def childFull : List (Literal Nat) := [(184, true), (211, true), (214, true), (221, true), (237, true), (261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, false), (259, true), (246, false), (244, false), (248, false), (252, true), (218, false), (210, true)]

def childGuard : List (Literal Nat) := [(184, true), (211, true), (214, true), (221, true), (237, true), (261, false), (262, false), (266, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (252, true), (210, true)]

private def childTickets : List Ticket := [((263, false), [.guard (211, true), .guard (237, true), .guard (263, true), .red 25 211]), ((264, false), [.guard (210, true), .guard (237, true), .guard (264, true), .red 26 210]), ((265, false), [.guard (252, true), .guard (265, true), .pair 12]), ((267, false), [.guard (237, true), .guard (252, true), .guard (267, true), .red 14 237]), ((275, true), [.guard (214, true), .guard (237, true), .red 22 214, .guard (261, false), .guard (262, false), .guard (211, true), .red 25 211, .guard (210, true), .red 26 210, .guard (252, true), .pair 12, .guard (266, false), .red 14 237, .guard (268, false), .guard (269, false), .guard (270, false), .guard (271, false), .guard (272, false), .guard (273, false), .guard (274, false), .guard (275, false), .end276, .blue 0 260]), ((258, false), [.guard (184, true), .guard (221, true), .guard (258, true), .red 36 184]), ((259, true), [.guard (184, true), .guard (221, true), .red 36 184, .guard (259, false), .guard (214, true), .guard (237, true), .red 22 214, .guard (261, false), .guard (262, false), .guard (211, true), .red 25 211, .guard (210, true), .red 26 210, .guard (252, true), .pair 12, .guard (266, false), .red 14 237, .guard (268, false), .guard (269, false), .guard (270, false), .guard (271, false), .guard (272, false), .guard (273, false), .guard (274, false), .blue 0 258]), ((246, false), [.guard (214, true), .guard (246, true), .pair 31]), ((244, false), [.guard (184, true), .guard (214, true), .guard (244, true), .red 29 184]), ((248, false), [.guard (184, true), .guard (221, true), .red 36 184, .guard (237, true), .guard (248, true), .red 10 237, .guard (214, true), .red 22 214, .guard (261, false), .guard (262, false), .guard (211, true), .red 25 211, .guard (210, true), .red 26 210, .guard (252, true), .pair 12, .guard (266, false), .red 14 237, .guard (268, false), .guard (269, false), .guard (270, false), .guard (271, false), .guard (272, false), .guard (273, false), .guard (274, false), .blue 0 258]), ((218, false), [.guard (184, true), .guard (218, true), .guard (252, true), .red 33 184])]

theorem child_guard_implies_original (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hg : MatchesCube f childGuard) : MatchesCube f childFull :=
  extend childFull childGuard childTickets (by decide +kernel) f hs hg
#print axioms child_guard_implies_original

end Green17Bridge.FrontierSix.Reduced
