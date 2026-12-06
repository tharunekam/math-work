import KernelBridge

namespace W117Canonical1874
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
[(213, false), (236, false), (259, false)],
[(213, false), (244, false), (275, false)],
[(180, false), (213, false), (246, false)],
[(132, false), (174, false), (216, false)],
[(148, true), (156, true), (164, true), (172, true), (180, true), (188, true), (196, true), (204, true), (212, true), (220, true), (228, true), (236, true), (244, true), (252, true), (260, true), (268, true), (276, true)],
[(114, true), (124, true), (134, true), (144, true), (154, true), (164, true), (174, true), (184, true), (194, true), (204, true), (214, true), (224, true), (234, true), (244, true), (254, true), (264, true), (274, true)],
[(20, true), (36, true), (52, true), (68, true), (84, true), (100, true), (116, true), (132, true), (148, true), (164, true), (180, true), (196, true), (212, true), (228, true), (244, true), (260, true), (276, true)],
[(214, false), (246, false)],
[(154, false), (216, false)],
[(148, false), (213, false)],
[(276, false)]
]
def certifiedRows : List (CNF.Clause Nat) := [
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false), (116, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false), (116, true), (260, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false), (116, true), (260, true), (100, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false), (116, true), (260, true), (100, true), (20, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false), (116, true), (260, true), (100, true), (20, true), (52, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false), (116, true), (260, true), (100, true), (20, true), (52, true), (84, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false), (116, true), (260, true), (100, true), (20, true), (52, true), (84, true), (36, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false), (116, true), (260, true), (100, true), (20, true), (52, true), (84, true), (36, true), (68, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, true), (184, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, true), (184, true), (234, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, true), (184, true), (234, true), (144, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, true), (184, true), (234, true), (144, true), (134, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, true), (184, true), (234, true), (144, true), (134, true), (194, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, true), (184, true), (234, true), (144, true), (134, true), (194, true), (254, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, true), (184, true), (234, true), (144, true), (134, true), (194, true), (254, true), (124, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, true), (184, true), (234, true), (144, true), (134, true), (194, true), (254, true), (124, true), (114, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, true), (260, false)],
[(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, true), (260, true), (252, false)]
]
def signedGuard : List (Nat × Bool) := [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, false), (259, true), (246, true), (213, true), (212, false), (224, false), (220, false), (216, true)]
def guardUnits : List (CNF.Clause Nat) := signedGuard.map fun p => [p]

private theorem sourceModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ sourceRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [sourceRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 213 23).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 213 23 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 213 31).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 213 31 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 180 33).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 180 33 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 132 42).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 132 42 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 148 8).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 148 8 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 114 10).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 114 10 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 20 16).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 20 16 (by decide) (by decide) (by decide))))
  · change (pairClause 32).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 32 (by decide) (by decide)))))
  · change (pairClause 62).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 62 (by decide) (by decide)))))
  · change (pairClause 65).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 65 (by decide) (by decide)))))
  · exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp))))

def localFormula : CNF Nat := ⟨(sourceRows ++ (certifiedRows ++ guardUnits)).toArray⟩

def steps : List RUP.Step := [
  ([(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false), (174, false)], [11, 2, 3, 10, 4, 12, 13, 14, 15, 16, 17, 18, 7, 19]),
  ([(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false), (172, true), (196, true), (204, true), (164, true), (188, true), (228, true), (156, false)], [8, 2, 9, 59, 20, 21, 22, 23, 24, 25, 26, 6, 27]),
  ([(261, true), (262, true), (263, true), (264, true), (265, true), (266, true), (267, true), (268, true), (269, true), (270, true), (271, true), (272, true), (273, true), (274, true), (275, false), (258, true), (259, false), (246, false), (213, false), (212, true), (224, true), (220, true), (216, false)], [11, 1, 2, 3, 10, 28, 29, 30, 31, 32, 33, 60, 34, 5, 35]),
  ([], [36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 61])
]

private theorem checked : RUP.replay localFormula.clauses steps = true := by decide +kernel

theorem assemble (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (cert : ∀ c ∈ certifiedRows, c.eval f = true)
    (holds : ∀ p ∈ signedGuard, f p.1 = p.2) : False := by
  have hno := RUP.sound localFormula steps checked f
  have yes : localFormula.eval f = true := by
    rw [CNF.eval, localFormula, List.all_toArray, List.all_eq_true]
    intro c hc
    rcases List.mem_append.mp hc with src | more
    · exact sourceModels f hf c src
    rcases List.mem_append.mp more with proved | unit
    · exact cert c proved
    rcases List.mem_map.mp unit with ⟨p, hp, rfl⟩
    rcases p with ⟨v,b⟩
    exact List.any_eq_true.mpr ⟨(v,b), by simp, by simp [holds (v,b) hp]⟩
  rw [yes] at hno
  cases hno

end W117Canonical1874
#print axioms W117Canonical1874.assemble
