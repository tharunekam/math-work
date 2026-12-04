/- SPDX-License-Identifier: Apache-2.0
Serialize actual decorated emissions into thirteen analysis chunks.
No marks or arity arguments are changed by this operation.
-/
import W19DecoratedEmission
import W19GraphSampling
import W19FirstRunSemantics
import Mathlib.Data.List.OfFn
namespace W19ThirteenSerialization
open W19DecoratedEmission W19GraphSampling W19EmissionBlocks W19FirstRunSemantics

def blockAt (ds : List Decor) (i : Fin 13) : Decor := ds[i.val]?.getD (false,[])
def chunkOf : List Leaf → Chunk
  | [] => ⟨0,[]⟩
  | x::xs => ⟨x.2,xs.map Prod.snd⟩
def chunks (ds : List Decor) (i : Fin 13) : Chunk := chunkOf (blockAt ds i).2

theorem ofFn_blocks (ds : List Decor) (hl : ds.length=13) : List.ofFn (blockAt ds) = ds := by
  apply List.ext_getElem
  · simpa using hl.symm
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    change ds[i]?.getD (false,[]) = ds[i]
    rw [List.getElem?_eq_getElem h₂]
    rfl

theorem thirteen_ofFn (q : Fin 13 → Chunk) : thirteen q = List.ofFn q := rfl

theorem thirteen_chunks (ds : List Decor) (hl : ds.length=13) :
    thirteen (chunks ds) = ds.map (fun d => chunkOf d.2) := by
  rw [thirteen_ofFn]
  exact (List.ofFn_comp' (blockAt ds) (fun d => chunkOf d.2)).trans
    (congrArg (List.map (fun d => chunkOf d.2)) (ofFn_blocks ds hl))

theorem length_of_colours {ds : List Decor} (hc : ds.map Prod.fst = [false,true]++shape 5) :
    ds.length=13 := by
  have e := congrArg List.length hc
  simpa only [List.length_map,show ([false,true]++shape 5).length = 13 from by decide] using e

theorem blockAt_colour {ds : List Decor} (hc : ds.map Prod.fst = [false,true]++shape 5) (i : Fin 13) :
    (blockAt ds i).1 = decide (i.val%2=1) := by
  have eq : List.ofFn (fun i => (blockAt ds i).1) = List.ofFn (fun i : Fin 13 => decide (i.val%2=1)) := by
    rw [List.ofFn_comp' (blockAt ds) Prod.fst,ofFn_blocks ds (length_of_colours hc),hc]
    decide
  exact congrFun (List.ofFn_injective eq) i

private def color (b : Bool) : Fin 2 := if b then 1 else 0
private theorem stamp_out (b : Bool) (s : ℕ) (xs : List Leaf) :
    (stamp b s xs).map out = xs.map (fun l => action (color b) l.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨t,h⟩ := l
    cases b <;> simp [stamp,out,color,action,ih]

theorem events_out (a b : ℕ) (ds : List Decor) :
    (events a b ds).map out = ds.flatMap (fun d => d.2.map (fun l => action (color d.1) l.2)) := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih => obtain ⟨o,xs⟩ := d; cases o <;> simp [events,stamp_out,ih]

private def Colors : Nat → List Bool → Prop
  | _,[] => True
  | r,o::os => color o = side r ∧ Colors (r+1) os

private theorem encodes (r : ℕ) (ds : List Decor) (hc : Colors r (ds.map Prod.fst))
    (hn : ∀ d∈ds,d.2 ≠ []) :
    ds.flatMap (fun d => d.2.map (fun l => action (color d.1) l.2)) =
      encode r (ds.map (fun d => chunkOf d.2)) := by
  induction ds generalizing r with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨o,xs⟩ := d
    obtain ⟨co,cs⟩ := hc
    have e := ih (r+1) cs (fun v hv => hn v (List.mem_cons_of_mem _ hv))
    cases xs with
    | nil => exact (hn _ List.mem_cons_self rfl).elim
    | cons l ls =>
      simp [encode,chunkOf,List.map_map,Function.comp_def,co] at e ⊢
      exact e

theorem serialize (a b : ℕ) (ds : List Decor) (hc : ds.map Prod.fst = [false,true]++shape 5)
    (hn : ∀ d∈ds,d.2≠[]) :
    (events a b ds).map out = encode 0 (thirteen (chunks ds)) := by
  rw [events_out,thirteen_chunks ds (length_of_colours hc)]
  apply encodes _ _ _ hn
  rw [hc]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end W19ThirteenSerialization
