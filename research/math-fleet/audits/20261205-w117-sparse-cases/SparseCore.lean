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

end Green17Bridge.Sparse
