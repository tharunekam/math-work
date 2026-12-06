import KernelBridge

namespace W117OriginalConsequences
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

namespace Case463
def originalRows : List (CNF.Clause Nat) := [
[(216, false), (232, false), (248, false)],
[(203, false), (232, false), (261, false)],
[(112, false), (180, false), (248, false)],
[(99, false), (180, false), (261, false)],
[(34, false), (141, false), (248, false)],
[(21, false), (141, false), (261, false)],
[(21, true), (34, true), (47, true), (60, true), (73, true), (86, true), (99, true), (112, true), (125, true), (138, true), (151, true), (164, true), (177, true), (190, true), (203, true), (216, true), (229, true)]
]
def assumptions : List (Nat × Bool) := [(261, true), (248, true), (229, false), (232, true), (180, true), (151, false), (125, false), (86, false), (73, false), (138, false), (164, false), (177, false), (60, false), (47, false), (190, false)]
def forbidden : List (Nat × Bool) := assumptions ++ [(141, true)]
def formula : CNF Nat := ⟨(originalRows ++ forbidden.map (fun p => [p])).toArray⟩
def trace : List RUP.Step := [([], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 1, 2, 3, 4, 5, 6, 7])]

private theorem satisfied (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ originalRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [originalRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 216 16).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 216 16 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 203 29).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 203 29 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 112 68).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 112 68 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 99 81).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 99 81 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 34 107).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 34 107 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 21 120).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 21 120 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 21 13).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 21 13 (by decide) (by decide) (by decide))))

private theorem cert : RUP.replay formula.clauses trace = true := by decide +kernel

theorem forced (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (hs : ∀ p ∈ assumptions, f p.1 = p.2) : f 141 = false := by
  cases hx : f 141 with
  | false => rfl
  | true =>
    exfalso
    have hno := RUP.sound formula trace cert f
    have actual : formula.eval f = true := by
      rw [CNF.eval, formula, List.all_toArray, List.all_eq_true]
      intro c hc
      rcases List.mem_append.mp hc with source | unit
      · exact satisfied f hf c source
      rcases List.mem_map.mp unit with ⟨p, hp, rfl⟩
      have value : f p.1 = p.2 := by
        rcases List.mem_append.mp hp with old | extra
        · exact hs p old
        · rcases List.mem_singleton.mp extra with rfl
          exact hx
      exact List.any_eq_true.mpr ⟨p, by simp, by simp [value]⟩
    rw [actual] at hno
    cases hno
#print axioms forced
end Case463

namespace Case980
def originalRows : List (CNF.Clause Nat) := [
[(236, false), (242, false), (248, false)],
[(237, false), (248, false), (259, false)],
[(235, false), (248, false), (261, false)],
[(208, false), (225, false), (242, false)],
[(208, false), (228, false), (248, false)],
[(193, false), (226, false), (259, false)],
[(193, false), (227, false), (261, false)],
[(225, true), (226, true), (227, true), (228, true), (229, true), (230, true), (231, true), (232, true), (233, true), (234, true), (235, true), (236, true), (237, true), (238, true), (239, true), (240, true), (241, true)],
[(240, false), (259, false)]
]
def assumptions : List (Nat × Bool) := [(261, true), (248, true), (229, false), (232, false), (238, false), (241, false), (259, true), (208, true), (231, false), (230, false), (233, false), (234, false), (239, false), (242, true)]
def forbidden : List (Nat × Bool) := assumptions ++ [(193, true)]
def formula : CNF Nat := ⟨(originalRows ++ forbidden.map (fun p => [p])).toArray⟩
def trace : List RUP.Step := [([], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 3, 2, 9, 5, 1, 4, 6, 7, 8])]

private theorem satisfied (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) :
    ∀ c ∈ originalRows, c.eval f = true := by
  rw [CNF.eval, counterexampleCNF, List.all_toArray, List.all_eq_true] at hf
  intro c hc
  simp only [originalRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (apClause 2 false 236 6).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 236 6 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 237 11).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 237 11 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 235 13).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 235 13 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 208 17).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 208 17 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 208 20).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 208 20 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 193 33).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 193 33 (by decide) (by decide) (by decide)))
  · change (apClause 2 false 193 34).eval f = true
    exact hf _ (List.mem_append_left _ (apMem 2 false 193 34 (by decide) (by decide) (by decide)))
  · change (apClause 16 true 225 1).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_left _ (apMem 16 true 225 1 (by decide) (by decide) (by decide))))
  · change (pairClause 19).eval f = true
    exact hf _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (pairMem 19 (by decide) (by decide)))))

private theorem cert : RUP.replay formula.clauses trace = true := by decide +kernel

theorem forced (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (hs : ∀ p ∈ assumptions, f p.1 = p.2) : f 193 = false := by
  cases hx : f 193 with
  | false => rfl
  | true =>
    exfalso
    have hno := RUP.sound formula trace cert f
    have actual : formula.eval f = true := by
      rw [CNF.eval, formula, List.all_toArray, List.all_eq_true]
      intro c hc
      rcases List.mem_append.mp hc with source | unit
      · exact satisfied f hf c source
      rcases List.mem_map.mp unit with ⟨p, hp, rfl⟩
      have value : f p.1 = p.2 := by
        rcases List.mem_append.mp hp with old | extra
        · exact hs p old
        · rcases List.mem_singleton.mp extra with rfl
          exact hx
      exact List.any_eq_true.mpr ⟨p, by simp, by simp [value]⟩
    rw [actual] at hno
    cases hno
#print axioms forced
end Case980

end W117OriginalConsequences
