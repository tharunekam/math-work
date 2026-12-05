import KernelBridge

namespace Green17Bridge

/-- A signed cube prescribes the value of every literal it contains. -/
def MatchesCube (f : Nat → Bool) (cube : List (Literal Nat)) : Prop :=
  ∀ l ∈ cube, f l.1 = l.2

/-- Extend the original formula with unit clauses representing one frontier cube. -/
def restrictCube (F : CNF Nat) (cube : List (Literal Nat)) : CNF Nat :=
  ⟨F.clauses ++ (cube.map (fun l => [l])).toArray⟩

theorem restrictCube_eval_of_matches (F : CNF Nat) (cube : List (Literal Nat))
    (f : Nat → Bool) (hs : F.eval f = true) (hg : MatchesCube f cube) :
    (restrictCube F cube).eval f = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hc
  rcases Array.mem_append.mp hc with horig | hguard
  · exact (Array.all_eq_true_iff_forall_mem.mp hs) c horig
  · have hc' : c ∈ cube.map (fun l => [l]) := by simpa using hguard
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc'
    simp [CNF.Clause.eval, hg l hl]

/-- A checked RUP refutation of a restricted formula excludes that cube in the original. -/
theorem exclude_verified_cube (F : CNF Nat) (cube : List (Literal Nat))
    (trace : List RUP.Step) (checked : RUP.replay (restrictCube F cube).clauses trace = true)
    (f : Nat → Bool) (hs : F.eval f = true) (hg : MatchesCube f cube) : False := by
  have hno := RUP.sound (restrictCube F cube) trace checked f
  rw [restrictCube_eval_of_matches F cube f hs hg] at hno
  contradiction

/-- Refuting every member of a covering collection refutes the unrestricted formula. -/
theorem unsat_of_residual_cover (F : CNF Nat) (cubes : List (List (Literal Nat)))
    (covers : ∀ f, F.eval f = true → ∃ cube ∈ cubes, MatchesCube f cube)
    (closed : ∀ cube ∈ cubes, (restrictCube F cube).Unsat) : F.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, hc, hg⟩ := covers f hs
  have hno := closed cube hc f
  rw [restrictCube_eval_of_matches F cube f hs hg] at hno
  contradiction

end Green17Bridge

#print axioms Green17Bridge.exclude_verified_cube
#print axioms Green17Bridge.unsat_of_residual_cover
