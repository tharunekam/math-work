import Mathlib

namespace FleetCertificate

/-- Zero certifies an ordinary terminal cap. T+1 executes the certified
    whole-window step with upper endpoint T. There are no unchecked jumps
    or externally supplied child states. -/
def windowPlan {α : Type*} (leaf : α → Bool)
    (children : α → ℕ → Option (List α)) : List ℕ → List α → Bool
  | [], todo => todo.isEmpty
  | _ :: _, [] => false
  | 0 :: code, s :: todo => if leaf s then windowPlan leaf children code todo else false
  | (T+1) :: code, s :: todo =>
    match children s T with
    | none => false
    | some kids => windowPlan leaf children code (kids ++ todo)

theorem windowPlan_sound {α : Type*} (Bad : α → Prop) (leaf : α → Bool)
    (children : α → ℕ → Option (List α)) (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, children s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ∀ code todo, windowPlan leaf children code todo = true → ∀ s ∈ todo, ¬ Bad s := by
  intro code
  induction code with
  | nil =>
    intro todo accepted s hs
    cases todo with
    | nil => simp at hs
    | cons a as => simp [windowPlan] at accepted
  | cons op code ih =>
    intro todo accepted s hs
    cases todo with
    | nil => simp at hs
    | cons head tail =>
      cases op with
      | zero =>
        cases live : leaf head with
        | false => simp [windowPlan,live] at accepted
        | true =>
          have next : windowPlan leaf children code tail = true := by
            simpa [windowPlan,live] using accepted
          rcases List.mem_cons.mp hs with rfl | rest
          · exact leaf_sound _ live
          · exact ih tail next s rest
      | succ T =>
        cases child : children head T with
        | none => simp [windowPlan,child] at accepted
        | some kids =>
          have next : windowPlan leaf children code (kids ++ tail) = true := by
            simpa [windowPlan,child] using accepted
          rcases List.mem_cons.mp hs with rfl | rest
          · intro bad
            obtain ⟨x,member,still⟩ := step_sound _ T kids child bad
            exact ih (kids++tail) next x (List.mem_append.mpr (Or.inl member)) still
          · exact ih (kids++tail) next s (List.mem_append.mpr (Or.inr rest))

end FleetCertificate
