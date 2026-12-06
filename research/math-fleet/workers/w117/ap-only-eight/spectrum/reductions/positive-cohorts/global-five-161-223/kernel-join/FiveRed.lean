import KernelBridge

namespace W117Five161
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
  [(208, false), (215, false), (222, false)],
  [(241, false), (248, false), (255, false)],
  [(241, false), (251, false), (261, false)],
  [(215, false), (228, false), (241, false)],
  [(222, false), (235, false), (248, false)],
  [(203, false), (222, false), (241, false)],
  [(215, false), (238, false), (261, false)],
  [(160, false), (191, false), (222, false)],
  [(183, false), (222, false), (261, false)],
  [(191, true), (195, true), (199, true), (203, true), (207, true), (211, true), (215, true), (219, true), (223, true), (227, true), (231, true), (235, true), (239, true), (243, true), (247, true), (251, true), (255, true)],
  [(163, true), (168, true), (173, true), (178, true), (183, true), (188, true), (193, true), (198, true), (203, true), (208, true), (213, true), (218, true), (223, true), (228, true), (233, true), (238, true), (243, true)],
  [(218, false), (248, false)],
  [(160, false), (219, false)]
]

def certifiedRows : List (CNF.Clause Nat) := [
  [(160, false), (222, false), (227, false), (241, false), (248, false), (261, false)],
  [(160, false), (222, false), (223, false), (241, false), (248, false), (261, false)],
  [(160, false), (222, false), (241, false), (243, false), (248, false), (261, false)],
  [(160, false), (211, false), (222, false), (241, false), (248, false), (261, false)],
  [(160, false), (222, false), (231, false), (241, false), (248, false), (261, false)],
  [(160, false), (222, false), (241, false), (247, false), (248, false), (261, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, true), (193, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, true), (193, true), (213, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, true), (193, true), (213, true), (163, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false), (188, true), (198, true), (173, true), (178, true), (168, true), (193, true), (213, true), (163, true), (233, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, true), (199, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, true), (199, true), (195, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, true), (199, true), (195, true), (207, false)],
  [(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, true), (199, true), (195, true), (207, true), (239, false)]
]

def redUnits : List (CNF.Clause Nat) := [
  [(160, true)],
  [(222, true)],
  [(241, true)],
  [(248, true)],
  [(261, true)]
]

private theorem sourceModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ sourceRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [sourceRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 208 7).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 208 7 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 241 7).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 241 7 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 241 10).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 241 10 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 215 13).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 215 13 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 222 13).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 222 13 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 203 19).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 203 19 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 215 23).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 215 23 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 160 31).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 160 31 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 183 39).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 183 39 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 191 4).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 191 4 (by decide) (by decide) (by decide))))
  · change (apClause 16 true 163 5).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 163 5 (by decide) (by decide) (by decide))))
  · change (pairClause 30).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 30 (by decide) (by decide)))))
  · change (pairClause 59).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 59 (by decide) (by decide)))))

def localFormula : CNF Nat := ⟨(sourceRows ++ (certifiedRows ++ redUnits)).toArray⟩

def steps : List RUP.Step := [
  ([(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true), (215, false)], [6, 12, 9, 1, 4, 7, 20, 21, 22, 23, 24, 25, 26, 27, 11, 28]),
  ([(160, false), (222, false), (241, false), (248, false), (261, false), (227, true), (223, true), (243, true), (211, true), (231, true), (247, true)], [13, 8, 6, 2, 5, 3, 38, 29, 30, 31, 10, 32]),
  ([(160, false), (222, false), (241, false), (248, false), (261, false)], [14, 15, 16, 17, 18, 19, 39]),
  ([], [33, 34, 35, 36, 37, 40])
]

private theorem checked : RUP.replay localFormula.clauses steps = true := by decide +kernel

theorem fiveRed (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (cert : ∀ c ∈ certifiedRows, c.eval f = true)
    (reds : ∀ i ∈ ([160,222,241,248,261] : List Nat), f i = true) : False := by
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
    · simp [reds 160 (by decide)]
    · simp [reds 222 (by decide)]
    · simp [reds 241 (by decide)]
    · simp [reds 248 (by decide)]
    · simp [reds 261 (by decide)]
  rw [yes] at hno
  cases hno

end W117Five161
#print axioms W117Five161.fiveRed
