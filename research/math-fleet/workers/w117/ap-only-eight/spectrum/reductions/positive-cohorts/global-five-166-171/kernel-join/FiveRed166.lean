import KernelBridge

namespace W117Five166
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
  [(170, false), (185, false), (200, false)],
  [(229, false), (245, false), (261, false)],
  [(210, false), (229, false), (248, false)],
  [(165, false), (190, false), (215, false)],
  [(190, false), (219, false), (248, false)],
  [(197, false), (229, false), (261, false)],
  [(170, false), (209, false), (248, false)],
  [(165, false), (213, false), (261, false)],
  [(208, true), (209, true), (210, true), (211, true), (212, true), (213, true), (214, true), (215, true), (216, true), (217, true), (218, true), (219, true), (220, true), (221, true), (222, true), (223, true), (224, true)],
  [(197, true), (200, true), (203, true), (206, true), (209, true), (212, true), (215, true), (218, true), (221, true), (224, true), (227, true), (230, true), (233, true), (236, true), (239, true), (242, true), (245, true)],
  [(167, true), (173, true), (179, true), (185, true), (191, true), (197, true), (203, true), (209, true), (215, true), (221, true), (227, true), (233, true), (239, true), (245, true), (251, true), (257, true), (263, true)],
  [(248, false), (263, false)],
  [(218, false), (248, false)],
  [(200, false), (239, false)],
  [(170, false), (224, false)]
]

def certifiedRows : List (CNF.Clause Nat) := [
  [(170, false), (203, false), (229, false), (248, false), (261, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, true), (239, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, true), (239, true), (233, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, true), (239, true), (233, true), (236, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, true), (206, true), (227, true), (239, true), (233, true), (236, true), (242, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, true), (233, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, true), (233, true), (257, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, true), (233, true), (257, true), (251, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false), (167, true), (173, true), (179, true), (227, true), (233, true), (257, true), (251, true), (191, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, true), (223, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, true), (223, true), (214, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, true), (223, true), (214, true), (216, false)],
  [(261, false), (248, false), (229, false), (165, false), (190, false), (170, false), (203, true), (208, true), (211, true), (212, true), (217, true), (220, true), (221, true), (223, true), (214, true), (216, true), (222, false)]
]

def redUnits : List (CNF.Clause Nat) := [
  [(261, true)],
  [(248, true)],
  [(229, true)],
  [(165, true)],
  [(170, true)]
]

private theorem sourceModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ sourceRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [sourceRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 170 15).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 170 15 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 229 16).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 229 16 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 210 19).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 210 19 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 165 25).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 165 25 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 190 29).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 190 29 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 197 32).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 197 32 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 170 39).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 170 39 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 165 48).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 165 48 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 208 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 208 1 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 197 3).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 197 3 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 167 6).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 167 6 (by decide) (by decide) (by decide))))
  · change (pairClause 15).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 15 (by decide) (by decide)))))
  · change (pairClause 30).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 30 (by decide) (by decide)))))
  · change (pairClause 39).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 39 (by decide) (by decide)))))
  · change (pairClause 54).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 54 (by decide) (by decide)))))

def localFormula : CNF Nat := ⟨(sourceRows ++ (certifiedRows ++ redUnits)).toArray⟩

def steps : List RUP.Step := [
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, false), (203, true), (212, true), (215, true), (221, true), (230, true), (200, false)], [12, 2, 6, 7, 1, 14, 27, 28, 29, 30, 31, 32, 33, 11, 34]),
  ([(261, false), (248, false), (229, false), (165, false), (190, true), (170, false)], [13, 2, 6, 7, 15, 16, 17, 18, 19, 20, 50, 21, 22, 23, 24, 25, 10, 26]),
  ([(261, false), (248, false), (229, false), (165, false), (190, false), (170, false)], [13, 3, 8, 4, 5, 7, 15, 16, 35, 36, 37, 38, 39, 40, 41, 42, 43, 9, 44]),
  ([(261, false), (248, false), (229, false), (165, false), (170, false)], [51, 52]),
  ([], [45, 46, 47, 48, 49, 53])
]

private theorem checked : RUP.replay localFormula.clauses steps = true := by decide +kernel

theorem fiveRed (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (cert : ∀ c ∈ certifiedRows, c.eval f = true)
    (reds : ∀ i ∈ ([261,248,229,165,170] : List Nat), f i = true) : False := by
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
    · simp [reds 170 (by decide)]
  rw [yes] at hno
  cases hno

end W117Five166
#print axioms W117Five166.fiveRed
