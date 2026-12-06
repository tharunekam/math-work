import KernelBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace W117Canonical992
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
[(259, false), (260, false), (261, false)],
[(248, false), (259, false), (270, false)],
[(235, false), (248, false), (261, false)],
[(85, false), (175, false), (265, false)],
[(195, true), (200, true), (205, true), (210, true), (215, true), (220, true), (225, true), (230, true), (235, true), (240, true), (245, true), (250, true), (255, true), (260, true), (265, true), (270, true), (275, true)],
[(240, false), (259, false)]
]
def certifiedRows : List (CNF.Clause Nat) := [
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, false)],
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, true), (225, false)],
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, true), (225, true), (230, false)],
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, true), (225, true), (230, true), (245, false)],
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, true), (225, true), (230, true), (245, true), (200, false)],
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, true), (225, true), (230, true), (245, true), (200, true), (255, false)],
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, true), (225, true), (230, true), (245, true), (200, true), (255, true), (275, false)],
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, true), (225, true), (230, true), (245, true), (200, true), (255, true), (275, true), (210, false)],
[(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false), (195, true), (225, true), (230, true), (245, true), (200, true), (255, true), (275, true), (210, true), (215, false)]
]
def signedGuard : List (Nat × Bool) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (247, false), (250, false), (253, false), (259, true), (205, false), (214, false), (208, false), (211, false), (217, false), (220, false), (226, true), (157, false), (169, false), (175, true), (97, false), (121, false), (133, false), (109, false), (85, true)]
def guardUnits : List (CNF.Clause Nat) := signedGuard.map fun p => [p]

private theorem sourceModels (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ sourceRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [sourceRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 259 1).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 259 1 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 248 11).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 248 11 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 235 13).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 235 13 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 85 90).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 85 90 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 195 5).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 195 5 (by decide) (by decide) (by decide))))
  · change (pairClause 19).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 19 (by decide) (by decide)))))

def localFormula : CNF Nat := ⟨(sourceRows ++ (certifiedRows ++ guardUnits)).toArray⟩

def steps : List RUP.Step := [
  ([(261, false), (248, false), (229, true), (232, true), (238, true), (241, true), (247, true), (250, true), (253, true), (259, false), (205, true), (214, true), (208, true), (211, true), (217, true), (220, true), (226, false), (157, true), (169, true), (175, false), (97, true), (121, true), (133, true), (109, true), (85, false)], [3, 1, 2, 6, 4, 7, 8, 9, 10, 11, 12, 13, 14, 5, 15]),
  ([], [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41])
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

end W117Canonical992
#print axioms W117Canonical992.assemble
