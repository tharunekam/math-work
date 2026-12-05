import ExactOriginalEight

/-! Disjoint first-blue cases on the genuine eight-red exclusion for the first-red 261 branch. -/

namespace GreenHitting

/-- The index is zero-based in [248, 229, 165, 190, 203, 204, 169]. -/
inductive FirstBlue7 (f : Nat → Bool) : Fin 7 → Prop where
  | at248 (h248 : f 248 = false) : FirstBlue7 f 0
  | at229 (h248 : f 248 = true) (h229 : f 229 = false) : FirstBlue7 f 1
  | at165 (h248 : f 248 = true) (h229 : f 229 = true) (h165 : f 165 = false) : FirstBlue7 f 2
  | at190 (h248 : f 248 = true) (h229 : f 229 = true) (h165 : f 165 = true) (h190 : f 190 = false) : FirstBlue7 f 3
  | at203 (h248 : f 248 = true) (h229 : f 229 = true) (h165 : f 165 = true) (h190 : f 190 = true) (h203 : f 203 = false) : FirstBlue7 f 4
  | at204 (h248 : f 248 = true) (h229 : f 229 = true) (h165 : f 165 = true) (h190 : f 190 = true) (h203 : f 203 = true) (h204 : f 204 = false) : FirstBlue7 f 5
  | at169 (h248 : f 248 = true) (h229 : f 229 = true) (h165 : f 165 = true) (h190 : f 190 = true) (h203 : f 203 = true) (h204 : f 204 = true) (h169 : f 169 = false) : FirstBlue7 f 6

theorem firstBlue7_unique {f : Nat → Bool} {i j : Fin 7}
    (hi : FirstBlue7 f i) (hj : FirstBlue7 f j) : i = j := by
  cases hi <;> cases hj <;> simp_all

theorem firstBlue7_cover (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) (h261 : f 261 = true) :
    ∃ i : Fin 7, FirstBlue7 f i := by
  cases h248 : f 248 with
  | false => exact ⟨0, .at248 h248⟩
  | true =>
    cases h229 : f 229 with
    | false => exact ⟨1, .at229 h248 h229⟩
    | true =>
      cases h165 : f 165 with
      | false => exact ⟨2, .at165 h248 h229 h165⟩
      | true =>
        cases h190 : f 190 with
        | false => exact ⟨3, .at190 h248 h229 h165 h190⟩
        | true =>
          cases h203 : f 203 with
          | false => exact ⟨4, .at203 h248 h229 h165 h190 h203⟩
          | true =>
            cases h204 : f 204 with
            | false => exact ⟨5, .at204 h248 h229 h165 h190 h203 h204⟩
            | true =>
              cases h169 : f 169 with
              | false => exact ⟨6, .at169 h248 h229 h165 h190 h203 h204 h169⟩
              | true =>
                apply False.elim
                apply eight_excluded f hf
                intro x hx
                simp [eightSeeds] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem firstBlue7_existsUnique (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) (h261 : f 261 = true) :
    ∃! i : Fin 7, FirstBlue7 f i := by
  obtain ⟨i, hi⟩ := firstBlue7_cover f hf h261
  exact ⟨i, hi, fun j hj => firstBlue7_unique hj hi⟩

theorem firstBlue7_elim {P : Prop} (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) (h261 : f 261 = true)
    (branches : ∀ i : Fin 7, FirstBlue7 f i → P) : P := by
  obtain ⟨i, hi⟩ := firstBlue7_cover f hf h261
  exact branches i hi

end GreenHitting
#print axioms GreenHitting.firstBlue7_unique
#print axioms GreenHitting.firstBlue7_cover
#print axioms GreenHitting.firstBlue7_existsUnique
#print axioms GreenHitting.firstBlue7_elim
