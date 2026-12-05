import ResidualCases

namespace Green17Bridge.Sparse

/-- Each constructor records the geometric origin of a clause or a literal of the cube. -/
inductive Origin where
  | red (j a : Nat)
  | blue (j a : Nat)
  | pair (j : Nat)
  | end277
  | end276
  | witness
  | guard (l : Literal Nat)

def Origin.clause : Origin → CNF.Clause Nat
  | .red j a => apClause 2 false a (j + 1)
  | .blue j a => apClause 16 true a (j + 1)
  | .pair j => pairClause (j + 1)
  | .end277 => [(277, false)]
  | .end276 => [(276, false)]
  | .witness => witnessClause
  | .guard l => [l]

def Origin.valid (cube : List (Literal Nat)) : Origin → Bool
  | .red j a => decide (j < 277 / 2 ∧ a < 278 - 2 * (j + 1))
  | .blue j a => decide (j < 277 / 16 ∧ a < 278 - 16 * (j + 1))
  | .pair j => decide (j < 139)
  | .end277 | .end276 | .witness => true
  | .guard l => cube.contains l

private theorem ap_mem (m j a : Nat) (b : Bool)
    (h : j < 277 / m ∧ a < 278 - m * (j + 1)) :
    apClause m b a (j + 1) ∈ apClauses m b :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr h.1,
    List.mem_map.mpr ⟨a, List.mem_range.mpr h.2, rfl⟩⟩

private theorem from_original (c : CNF.Clause Nat) (f : Nat → Bool)
    (hs : counterexampleCNF.eval f = true)
    (h : c ∈ apClauses 2 false ++ (apClauses 16 true ++ (pairClauses ++
      [[(277, false)], [(276, false)], witnessClause]))) : c.eval f = true := by
  exact (Array.all_eq_true_iff_forall_mem.mp hs) c (by simpa [counterexampleCNF] using h)

theorem Origin.satisfied (r : Origin) (cube : List (Literal Nat))
    (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube) (hv : r.valid cube = true) :
    r.clause.eval f = true := by
  cases r with
  | red j a =>
    exact from_original _ f hs (List.mem_append.mpr (Or.inl
      (ap_mem 2 j a false (of_decide_eq_true hv))))
  | blue j a =>
    exact from_original _ f hs (List.mem_append.mpr (Or.inr
      (List.mem_append.mpr (Or.inl (ap_mem 16 j a true (of_decide_eq_true hv))))))
  | pair j =>
    have h : j < 139 := of_decide_eq_true hv
    apply from_original _ f hs
    apply List.mem_append.mpr; right
    apply List.mem_append.mpr; right
    apply List.mem_append.mpr; left
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr h, rfl⟩
  | end277 => exact from_original _ f hs (by simp [Origin.clause])
  | end276 => exact from_original _ f hs (by simp [Origin.clause])
  | witness => exact from_original _ f hs (by simp [Origin.clause])
  | guard l =>
    have h : l ∈ cube := by simpa [Origin.valid] using hv
    simp [Origin.clause, CNF.Clause.eval, hc l h]

def formula (rows : List Origin) : CNF Nat := ⟨(rows.map Origin.clause).toArray⟩

theorem exclude (rows : List Origin) (cube : List (Literal Nat))
    (trace : List RUP.Step) (provenance : rows.all (Origin.valid cube) = true)
    (checked : RUP.replay (formula rows).clauses trace = true)
    (f : Nat → Bool) (hs : counterexampleCNF.eval f = true) (hc : MatchesCube f cube) : False := by
  have hsat : (formula rows).eval f = true := by
    rw [CNF.eval, formula, List.all_toArray, List.all_eq_true]
    intro c hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact r.satisfied cube f hs hc (List.all_eq_true.mp provenance r hr)
  have hu := RUP.sound (formula rows) trace checked f
  exact Bool.noConfusion (hsat.symm.trans hu)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cube124 : List (Literal Nat) :=
  [(261, false), (262, false), (263, false), (264, false), (265, false), (266, false), (267, false), (268, false), (269, false), (270, false), (271, false), (272, false), (273, false), (274, false), (275, true), (258, true), (245, false), (243, true), (229, false), (232, false), (235, false), (244, false), (247, false), (250, false), (256, true), (205, false), (202, false), (217, false), (214, true), (221, false), (213, false), (225, true), (197, true), (181, false), (187, true), (226, false), (227, true), (171, false), (186, false), (191, false), (216, true), (168, false), (165, false), (166, false), (173, true), (222, true)]

def rows124 : List Origin :=
  [.red 0 143, .red 0 182, .red 1 141, .red 1 214, .red 1 223, .red 1 256, .red 2 219, .red 5 210,
    .red 6 183, .red 6 190, .red 8 164, .red 9 163, .red 9 177, .red 10 111, .red 10 134, .red 10 203,
    .red 12 201, .red 12 214, .red 12 230, .red 13 159, .red 14 167, .red 14 228, .red 15 182, .red 16 111,
    .red 16 156, .red 16 180, .red 16 197, .red 16 222, .red 16 241, .red 17 207, .red 18 178, .red 18 187,
    .red 18 237, .red 20 183, .red 22 197, .red 23 227, .red 25 164, .red 25 173, .red 26 129, .red 26 160,
    .red 26 173, .red 26 189, .red 27 117, .red 27 169, .red 27 187, .red 28 158, .red 28 185, .red 28 198,
    .red 29 167, .red 30 81, .red 30 194, .red 30 196, .red 31 211, .red 32 129, .red 32 183, .red 32 192,
    .red 33 148, .red 33 188, .red 34 152, .red 35 84, .red 37 97, .red 37 149, .red 37 182, .red 38 144,
    .red 39 142, .red 39 147, .red 40 115, .red 40 132, .red 40 143, .red 40 173, .red 41 141, .red 41 172,
    .red 41 174, .red 42 97, .red 42 130, .red 42 139, .red 43 99, .red 43 139, .red 43 170, .red 44 97,
    .red 45 151, .red 47 179, .red 48 124, .red 49 114, .red 49 143, .red 49 175, .red 50 112, .red 50 173,
    .red 51 121, .red 53 143, .red 55 131, .red 57 98, .red 58 138, .red 58 157, .red 60 121, .red 60 126,
    .red 60 136, .red 60 153, .red 63 97, .red 64 97, .red 68 114, .red 68 118, .red 69 103, .red 70 72,
    .red 71 39, .red 72 110, .red 73 108, .red 74 108, .red 77 119, .red 81 63, .red 82 90, .red 84 88,
    .red 86 69, .red 87 99, .red 95 24, .red 101 54, .blue 0 156, .blue 1 150, .blue 1 166, .blue 2 130,
    .blue 2 132, .blue 2 136, .blue 2 165, .blue 4 119, .blue 6 108, .blue 6 140, .blue 7 143, .blue 8 63,
    .blue 8 103, .blue 8 129, .blue 9 88, .blue 9 110, .blue 9 111, .blue 10 86, .blue 10 97, .blue 14 24,
    .pair 19, .pair 21, .pair 31, .pair 34, .pair 50, .pair 61, .pair 63, .pair 95,
    .guard (261, false), .guard (262, false), .guard (263, false), .guard (264, false), .guard (270, false), .guard (271, false), .guard (273, false), .guard (275, true),
    .guard (258, true), .guard (245, false), .guard (243, true), .guard (229, false), .guard (247, false), .guard (250, false), .guard (256, true), .guard (202, false),
    .guard (217, false), .guard (214, true), .guard (221, false), .guard (213, false), .guard (225, true), .guard (197, true), .guard (181, false), .guard (187, true),
    .guard (227, true), .guard (171, false), .guard (186, false), .guard (191, false), .guard (216, true), .guard (168, false), .guard (165, false), .guard (166, false),
    .guard (173, true), .guard (222, true)]

def trace124 : List RUP.Step :=
  [([(143, false), (182, false)], [177, 153, 112, 173, 152, 94, 168, 46, 20, 162, 40, 144, 159, 107, 166, 109, 75, 97, 165, 76, 178, 65, 57, 155, 81, 142, 103, 95, 176, 86, 69, 85, 160, 53, 63, 156, 137, 157, 129, 87, 44, 72, 31, 167, 122, 3, 59, 73, 47, 169, 52, 30, 4, 18, 90, 146, 134, 99, 100, 11, 175, 21, 174, 79, 170, 117, 92, 102, 91, 172, 17, 163, 27, 29, 145, 150, 133, 24, 93, 58, 23, 140, 22, 110, 104, 50, 111, 77, 43, 61, 1, 98, 26, 42, 128, 96, 131]),
   ([(143, false), (182, true)], [166, 159, 93, 168, 169, 66, 177, 176, 174, 162, 153, 79, 72, 173, 73, 141, 31, 26, 165, 69, 171, 178, 58, 56, 51, 52, 48, 119, 25, 175, 9, 17, 8, 7, 155, 22, 152, 33, 139, 70, 148, 151, 130, 143, 59, 142, 46, 40, 37, 118, 170, 13, 42, 10, 30, 164, 123, 54]),
   ([(143, false)], [179, 180]),
   ([(143, true)], [166, 152, 109, 177, 178, 83, 162, 68, 155, 81, 168, 20, 169, 49, 165, 86, 172, 38, 30, 45, 5, 27, 159, 28, 157, 70, 147, 150, 127, 153, 108, 173, 75, 71, 59, 12, 73, 47, 52, 4, 156, 18, 36, 146, 151, 135, 61, 93, 64, 66, 143, 98, 100, 175, 174, 170, 13, 26, 121, 39, 78, 62, 142, 106, 74, 40, 79, 9, 41, 8, 35, 19, 158, 6, 149, 132, 115, 89, 91, 99, 167, 17, 53, 163, 29, 145, 133, 105, 116, 113, 60, 114, 42, 34, 7, 138, 55, 148, 136, 84, 44, 82, 16, 161, 88, 137, 154, 101, 126, 2, 51, 124, 67, 97, 94, 31, 56, 32, 164, 125, 14, 80, 57, 176, 72, 120, 15]),
   ([], [181, 182])]

theorem origins124 : rows124.all (Origin.valid cube124) = true := by decide +kernel

theorem replay124 : RUP.replay (formula rows124).clauses trace124 = true := by decide +kernel

theorem excludes124 (f : Nat → Bool) (hs : counterexampleCNF.eval f = true)
    (hc : MatchesCube f cube124) : False :=
  exclude rows124 cube124 trace124 origins124 replay124 f hs hc

#print axioms excludes124

end Green17Bridge.Sparse
