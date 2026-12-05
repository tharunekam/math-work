module
public import ProjectionFinish
public import JoinCatalogueCore
public section
namespace Erdos132.Coverage.ProjectionUniversal
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.JoinCatalogue
open Erdos132.Coverage.ProjectionCovered Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage.ProjectionFinish

/-- The numerical certificate for a root gives exactly these two statements.
Its types use the same profile and edge lists as the terminal join certificate. -/
structure Complete (d : Data) : Prop where
  singles : ∀ y : Profile, y∈d.profiles ∨ Forbidden (graph (extensions false (codes d.root) 0 y.val 0))
  pairs : ∀ x y : Profile, ∀ c : Fin 4, x∈d.profiles → y∈d.profiles →
    ⟨y,c⟩∈d.adjacency x ∨ Forbidden (graph (extensions true (codes d.root) x.val y.val c))

@[expose] def On {α : Type} (p : α → Prop) (xs : List α) : Prop := ∀ a∈xs, p a

theorem on_nil {α : Type} {p : α → Prop} : On p [] := by
  intro a h
  exact (List.not_mem_nil h).elim

theorem on_cons {α : Type} {p : α → Prop} {x : α} {xs : List α}
    (hx : p x) (tail : On p xs) : On p (x::xs) := by
  intro a ha
  rcases List.mem_cons.mp ha with eq | mem
  · subst a; exact hx
  · exact tail a mem

theorem on_flatten {α : Type} {p : α → Prop} {xss : List (List α)}
    (every : On (On p) xss) : On p xss.flatten := by
  intro x hx
  obtain ⟨xs,hxs,mem⟩ := List.mem_flatten.mp hx
  exact every xs hxs x mem

theorem classify_all (ds : List Data) (checked : ds.all okay=true)
    (covers : ∀ i : Id, sites i=6 → excluded i=false → ∃ d∈ds, d.root=i)
    (complete : ∀ d∈ds, Complete d) (i : Id) (hi : sites i=6) (allowed : excluded i=false)
    (t : Triple) : Classified (ambient (codes i) t) := by
  obtain ⟨d,mem,root⟩ := covers i hi allowed
  have c := complete d mem
  have result := ProjectionFinish.classify (codes d.root) d.profiles d.adjacency d.words
    c.singles c.pairs ((List.all_eq_true.mp checked) d mem) t
  simpa only [root] using result

end Erdos132.Coverage.ProjectionUniversal
#print axioms Erdos132.Coverage.ProjectionUniversal.classify_all
