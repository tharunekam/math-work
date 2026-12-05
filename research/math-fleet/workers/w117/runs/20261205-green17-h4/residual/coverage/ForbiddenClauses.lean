import ResidualCases

namespace Green17Bridge

def forbidCube (cube : List (Literal Nat)) : CNF.Clause Nat :=
  cube.map (fun l => (l.1, !l.2))

private theorem not_own_negation (b : Bool) : b ≠ !b := by cases b <;> decide

private theorem eq_other_of_ne (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- A forbidden-cube clause is satisfied precisely when the assignment departs from its guard. -/
theorem forbidCube_eval_iff (cube : List (Literal Nat)) (f : Nat → Bool) :
    (forbidCube cube).eval f = true ↔ ¬ MatchesCube f cube := by
  constructor
  · intro ht hm
    obtain ⟨p, hp, hv⟩ := List.any_eq_true.mp ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    have bad : f l.1 = !l.2 := beq_iff_eq.mp hv
    exact not_own_negation l.2 ((hm l hl).symm.trans bad)
  · intro hn
    apply List.any_eq_true.mpr
    by_contra noWitness
    apply hn
    intro l hl
    by_contra hbad
    have hv := eq_other_of_ne _ _ hbad
    exact noWitness ⟨(l.1, !l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, by simp [hv]⟩

theorem forbidCube_of_replay (F : CNF Nat) (cube : List (Literal Nat)) (trace : List RUP.Step)
    (checked : RUP.replay (restrictCube F cube).clauses trace = true)
    (f : Nat → Bool) (hs : F.eval f = true) :
    (forbidCube cube).eval f = true :=
  (forbidCube_eval_iff cube f).mpr (exclude_verified_cube F cube trace checked f hs)

theorem strengthened_eval (F : CNF Nat) (used : List (List (Literal Nat)))
    (valid : ∀ f, F.eval f = true → ∀ c ∈ used, ¬ MatchesCube f c)
    (f : Nat → Bool) (hf : F.eval f = true) :
    (CNF.mk (F.clauses ++ (used.map forbidCube).toArray)).eval f = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hc
  rcases Array.mem_append.mp hc with hold | hnew
  · exact (Array.all_eq_true_iff_forall_mem.mp hf) c hold
  · have hm : c ∈ used.map forbidCube := by simpa using hnew
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    exact (forbidCube_eval_iff g f).mpr (valid f hf g hg)

end Green17Bridge

#print axioms Green17Bridge.forbidCube_eval_iff
#print axioms Green17Bridge.forbidCube_of_replay
#print axioms Green17Bridge.strengthened_eval
