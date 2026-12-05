import KernelBridge

namespace W117Five171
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
  [(167, false), (170, false), (173, false)],
  [(250, false), (261, false), (272, false)],
  [(248, false), (260, false), (272, false)],
  [(235, false), (248, false), (261, false)],
  [(229, false), (245, false), (261, false)],
  [(210, false), (229, false), (248, false)],
  [(229, false), (248, false), (267, false)],
  [(177, false), (203, false), (229, false)],
  [(203, false), (229, false), (255, false)],
  [(197, false), (229, false), (261, false)],
  [(137, false), (170, false), (203, false)],
  [(170, false), (203, false), (236, false)],
  [(170, false), (209, false), (248, false)],
  [(173, false), (217, false), (261, false)],
  [(117, false), (173, false), (229, false)],
  [(119, false), (190, false), (261, false)],
  [(180, true), (185, true), (190, true), (195, true), (200, true), (205, true), (210, true), (215, true), (220, true), (225, true), (230, true), (235, true), (240, true), (245, true), (250, true), (255, true), (260, true)],
  [(119, true), (128, true), (137, true), (146, true), (155, true), (164, true), (173, true), (182, true), (191, true), (200, true), (209, true), (218, true), (227, true), (236, true), (245, true), (254, true), (263, true)],
  [(128, true), (137, true), (146, true), (155, true), (164, true), (173, true), (182, true), (191, true), (200, true), (209, true), (218, true), (227, true), (236, true), (245, true), (254, true), (263, true), (272, true)],
  [(117, true), (127, true), (137, true), (147, true), (157, true), (167, true), (177, true), (187, true), (197, true), (207, true), (217, true), (227, true), (237, true), (247, true), (257, true), (267, true), (277, true)],
  [(248, false), (263, false)],
  [(218, false), (248, false)],
  [(180, false), (229, false)],
  [(128, false), (203, false)],
  [(277, false)]
]

def certifiedRows : List (CNF.Clause Nat) := [
  [(170, false), (200, false), (203, false), (229, false), (248, false), (261, false)],
  [(170, false), (182, false), (203, false), (229, false), (248, false), (261, false)],
  [(155, false), (170, false), (203, false), (229, false), (248, false), (261, false)],
  [(146, false), (170, false), (203, false), (229, false), (248, false), (261, false)],
  [(164, false), (170, false), (203, false), (229, false), (248, false), (261, false)],
  [(170, false), (203, false), (227, false), (229, false), (248, false), (261, false)],
  [(170, false), (203, false), (229, false), (248, false), (254, false), (261, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (147, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (147, true), (207, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (147, true), (207, true), (237, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (147, true), (207, true), (237, true), (127, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (147, true), (207, true), (237, true), (127, true), (187, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (147, true), (207, true), (237, true), (127, true), (187, true), (257, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (147, true), (207, true), (237, true), (127, true), (187, true), (257, true), (157, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (147, true), (207, true), (237, true), (127, true), (187, true), (257, true), (157, true), (247, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false), (205, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false), (205, true), (220, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false), (205, true), (220, true), (195, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false), (205, true), (220, true), (195, true), (185, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false), (205, true), (220, true), (195, true), (185, true), (225, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false), (205, true), (220, true), (195, true), (185, true), (225, true), (230, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false), (205, true), (220, true), (195, true), (185, true), (225, true), (230, true), (215, false)],
  [(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false), (205, true), (220, true), (195, true), (185, true), (225, true), (230, true), (215, true), (240, false)]
]

def redUnits : List (CNF.Clause Nat) := [
  [(170, true)],
  [(203, true)],
  [(229, true)],
  [(248, true)],
  [(261, true)]
]

private theorem sourceModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ sourceRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [sourceRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 167 3).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 167 3 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 250 11).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 250 11 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 248 12).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 248 12 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 235 13).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 235 13 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 229 16).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 229 16 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 210 19).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 210 19 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 229 19).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 229 19 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 177 26).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 177 26 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 203 26).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 203 26 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 197 32).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 197 32 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 137 33).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 137 33 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 170 33).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 170 33 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 170 39).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 170 39 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 173 44).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 173 44 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 117 56).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 117 56 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 119 71).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 119 71 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 180 5).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 180 5 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 119 9).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 119 9 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 128 9).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 128 9 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 117 10).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 117 10 (by decide) (by decide) (by decide))))
  · change (pairClause 15).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 15 (by decide) (by decide)))))
  · change (pairClause 30).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 30 (by decide) (by decide)))))
  · change (pairClause 49).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 49 (by decide) (by decide)))))
  · change (pairClause 75).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 75 (by decide) (by decide)))))
  · exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp))))

def localFormula : CNF Nat := ⟨(sourceRows ++ (certifiedRows ++ redUnits)).toArray⟩

def steps : List RUP.Step := [
  ([(170, false), (203, false), (229, false), (248, false), (261, false), (173, false), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true)], [25, 1, 11, 33, 8, 10, 7, 15, 14, 34, 35, 36, 37, 38, 39, 40, 20]),
  ([(170, false), (203, false), (229, false), (248, false), (261, false), (173, false)], [30, 29, 28, 27, 26, 32, 31, 55]),
  ([(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, false)], [30, 29, 28, 27, 26, 32, 31, 41]),
  ([(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true), (200, true), (182, true), (155, true), (146, true), (164, true), (227, true), (254, true), (119, false), (272, false)], [42, 23, 9, 6, 5, 4, 3, 2, 16, 43, 44, 45, 46, 47, 48, 49, 17]),
  ([(170, false), (203, false), (229, false), (248, false), (261, false), (173, true), (191, true)], [30, 29, 28, 27, 26, 13, 11, 32, 31, 24, 12, 5, 22, 21, 19, 18, 58]),
  ([(170, false), (203, false), (229, false), (248, false), (261, false)], [30, 29, 28, 27, 26, 56, 32, 31, 41, 59]),
  ([], [50, 51, 52, 53, 54, 60])
]

private theorem checked : RUP.replay localFormula.clauses steps = true := by decide +kernel

theorem fiveRed (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (cert : ∀ c ∈ certifiedRows, c.eval f = true)
    (reds : ∀ i ∈ ([170,203,229,248,261] : List Nat), f i = true) : False := by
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
    · simp [reds 170 (by decide)]
    · simp [reds 203 (by decide)]
    · simp [reds 229 (by decide)]
    · simp [reds 248 (by decide)]
    · simp [reds 261 (by decide)]
  rw [yes] at hno
  cases hno

end W117Five171
#print axioms W117Five171.fiveRed
