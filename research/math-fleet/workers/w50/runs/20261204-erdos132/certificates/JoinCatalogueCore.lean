module
public import TriangleOutcomes
public import ReducedExcluded
public section
namespace Erdos132.Coverage.JoinCatalogue
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.TriangleOutcomes
open Erdos132.Coverage.ProfileRules Erdos132.Coverage.ProfileGraph

structure Data where
  root : Id
  profiles : List Profile
  adjacency : Adjacency
  words : List Nat

@[expose] def okay (d : Data) : Bool :=
  verifyList (check (codes d.root) excluded) (triangles d.profiles d.adjacency) d.words

theorem classify (ds : List Data) (h : ds.all okay = true) (d : Data) (hd : d ∈ ds)
    (t : Triple) (hx : t.x ∈ d.profiles) (hp : compatible d.adjacency t) :
    ∃ w, (excluded (modelId w) = true ∨ (kept (modelId w) = true ∧ sites (modelId w) = 9)) ∧
      FullValid (t:=3) (by decide) (sites (modelId w)) (codes d.root) (codes (modelId w)) w
        (incoming t) (cross t) :=
  TriangleOutcomes.classify _ _ _ _ _ ((List.all_eq_true.mp h) d hd) t hx hp

theorem flatten_checked (pages : List (List Data)) (h : pages.all (fun p => p.all okay) = true) :
    pages.flatten.all okay = true := by
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨p,hp,mem⟩ := List.mem_flatten.mp hd
  exact List.all_eq_true.mp (List.all_eq_true.mp h p hp) d mem

end Erdos132.Coverage.JoinCatalogue
#print axioms Erdos132.Coverage.JoinCatalogue.classify
#print axioms Erdos132.Coverage.JoinCatalogue.flatten_checked
