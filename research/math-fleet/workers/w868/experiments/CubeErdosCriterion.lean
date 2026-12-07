import W868Draft.CubeCylinders
import FormalConjectures.ErdosProblems.«595»

/-! Exact equivalence between the registered existence assertion and full binary cube representations. -/

set_option autoImplicit false
set_option warningAsError true

namespace W868.CubeCoding
universe u

theorem natural_palette {α : Type u} (G : SimpleGraph α) :
    Token.Covered ℕ G ↔ Erdos595.IsCountableUnionOfTriangleFree G := by
  constructor
  · rintro ⟨H,free,cover⟩
    refine ⟨H,free,?_⟩
    ext x y
    simpa only [SimpleGraph.iSup_adj] using cover x y
  · rintro ⟨H,free,rfl⟩
    exact ⟨H,free,fun _ _ => SimpleGraph.iSup_adj⟩

/-- The left side is the registered existence assertion, at the same universe
as the binary-coordinate index on the right. -/
theorem root_iff_full_cube :
    (∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
      G.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree G) ↔
    (∃ (K : Type u) (_ : Infinite K) (H : SimpleGraph (Set K)),
      (∀ A B X Y, Profile A B X Y → (H.Adj A B ↔ H.Adj X Y)) ∧
      H.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree H) := by
  classical
  constructor
  · rintro ⟨V,hV,G,free,bad⟩
    let _ : Infinite V := hV
    let e : V ↪ (V → Bool) := ⟨fun v i => decide (i = v), by
      intro x y h
      have p : decide (x = x) = decide (x = y) := congrFun h x
      simpa using p⟩
    obtain ⟨H,_,_,inv,_,four,cover⟩ := full_cube_representation.{u,u,0} e G
    exact ⟨V,hV,H,inv,four.2 free,fun h =>
      bad ((natural_palette G).1 ((cover ℕ).1 ((natural_palette H).2 h)))⟩
  · rintro ⟨K,hK,H,_,free,bad⟩
    let _ : Infinite K := hK
    exact ⟨Set K,Infinite.of_injective (fun i : K => ({i} : Set K)) Set.singleton_injective,H,free,bad⟩

end W868.CubeCoding
#print axioms W868.CubeCoding.natural_palette
#print axioms W868.CubeCoding.root_iff_full_cube
