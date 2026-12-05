import F6SharedPropagation
namespace Green17FastPropagation.F6.Shared
open Green17FastPropagation Green17FastPropagation.F6

def ExcludedState (s : Marks) := ∀ f, Model f → s.correct f → False

theorem exclude_state (s : Marks) (t : Tree) (checked : t.checked s = true) : ExcludedState s :=
  fun f model known => t.impossible f s model known checked

theorem join_states (s : Marks) (n tape red blue v : Nat) (y b : Marks)
    (units : validated s n tape red blue = true)
    (ey : same ((merged s red blue).remember (v,true)) y = true)
    (eb : same ((merged s red blue).remember (v,false)) b = true)
    (closed_y : ExcludedState y) (closed_b : ExcludedState b) : ExcludedState s := by
  intro f model known
  have good := merged_correct f s n tape red blue model known units
  cases h : f v with
  | true =>
    apply closed_y f model
    rw [← same_implies_eq _ _ ey]
    exact remember_correct _ f _ good h
  | false =>
    apply closed_b f model
    rw [← same_implies_eq _ _ eb]
    exact remember_correct _ f _ good h

theorem finish (guard : List Lit) (root : Marks) (id : same (seed guard) root = true)
    (proof : ExcludedState root) : Excluded guard := by
  intro f model cube
  apply proof f model
  rw [← same_implies_eq _ _ id]
  exact seed_correct _ f cube

#print axioms join_states
end Green17FastPropagation.F6.Shared
