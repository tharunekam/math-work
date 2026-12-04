import Mathlib

/- Assemble after LeafSemantics and StepSemantics. These ordinary theorem
   combinators allow independent kernel computations to be joined without
   evaluating the cap at a chosen internal branch. -/
namespace FleetCertificate

theorem absent_of_search (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State) (fuel : ℕ)
    (accepted : search composite fuel s = true) : ¬ Counterexample s := by
  exact close_sound Counterexample (leafOK composite) (children composite)
    (leaf_sound composite sound) (children_sound composite sound) fuel s accepted

theorem branch_closed_of_children (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State) (cs : List State)
    (accepted : children composite s = some cs)
    (closed : ∀ t ∈ cs, ¬ Counterexample t) : ¬ Counterexample s := by
  intro bad
  obtain ⟨t, member, next⟩ := children_sound composite sound s cs accepted bad
  exact closed t member next

end FleetCertificate
