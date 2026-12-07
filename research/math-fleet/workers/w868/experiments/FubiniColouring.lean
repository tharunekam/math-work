import W868Draft.FubiniRealisation

set_option autoImplicit false
set_option warningAsError true

namespace W868.FubiniColouring
open Filter Set SimpleGraph
open W868.FubiniRealisation
universe u
variable {B V : Type u}

def trace (H : SimpleGraph B) (U : Ultrafilter B) : Set B :=
  {a | ∀ᶠ x in (U : Filter B), H.Adj a x}

/-- A finite maximal clique in any prescribed trace blocks every additional vertex. -/
theorem finite_blocker (H : SimpleGraph B) (finite : ∀ A, H.IsClique A → A.Finite) (S : Set B) :
    ∃ C : Finset B, (↑C : Set B) ⊆ S ∧ ∀ b ∈ S, ¬ ∀ a ∈ C, H.Adj a b := by
  classical
  let good : Set (Set B) := {A | A ⊆ S ∧ H.IsClique A}
  obtain ⟨M,hm⟩ := zorn_subset good (by
    intro chain sub lin
    refine ⟨⋃₀ chain,⟨Set.sUnion_subset fun A mem => (sub mem).1,?_⟩,
      fun A mem => Set.subset_sUnion_of_mem mem⟩
    intro a ha b hb ne
    obtain ⟨A,hA,aA⟩ := ha
    obtain ⟨B',hB,bB⟩ := hb
    rcases lin.total hA hB with f | g
    · exact (sub hB).2 (f aA) bB ne
    · exact (sub hA).2 aA (g bB) ne)
  have clique : H.IsClique M := hm.prop.2
  let C := (finite M clique).toFinset
  have id : (C : Set B) = M := Set.Finite.coe_toFinset _
  refine ⟨C,id ▸ hm.prop.1,?_⟩
  intro b hb every
  have adj (a : B) (ha : a ∈ M) := every a (show a ∈ (C : Set B) from id.symm ▸ ha)
  have larger : insert b M ∈ good :=
    ⟨Set.insert_subset hb hm.prop.1,SimpleGraph.isClique_insert.2
      ⟨clique,fun a ha _ => (adj a ha).symm⟩⟩
  have inM : b ∈ M := hm.le_of_ge larger (Set.subset_insert b M) (Set.mem_insert b M)
  exact (adj b inM).ne rfl

theorem finite_clique_colours [LinearOrder V] (H : SimpleGraph B)
    (finite : ∀ A, H.IsClique A → A.Finite) (U : V → Ultrafilter B) :
    ∃ paint : V → Finset B, ∀ ⦃x y⦄, (ordered H U).Adj x y → paint x ≠ paint y := by
  classical
  choose paint inside blocks using fun x => finite_blocker H finite (trace H (U x))
  have sep {x y : V} (edge : ∀ᶠ b in (U x : Filter B), b ∈ trace H (U y)) :
      paint x ≠ paint y := by
    intro eq
    have h (a : B) (ha : a ∈ paint x) : ∀ᶠ b in (U x : Filter B), H.Adj a b :=
      inside x ha
    have combined : ∀ᶠ b in (U x : Filter B), ∀ a ∈ paint x, H.Adj a b :=
      (Filter.eventually_all_finset _).2 h
    obtain ⟨b,hb,links⟩ := (edge.and combined).exists
    exact blocks y b hb (eq ▸ links)
  refine ⟨paint,fun {x y} edge => ?_⟩
  rcases edge with h | h
  · exact sep h.2
  · exact (sep h.2).symm

end W868.FubiniColouring
#print axioms W868.FubiniColouring.finite_blocker
#print axioms W868.FubiniColouring.finite_clique_colours
