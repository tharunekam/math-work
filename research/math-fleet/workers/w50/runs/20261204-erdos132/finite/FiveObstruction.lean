import FiveColors
import GramConnector
import Mathlib.Tactic.FieldSimp

namespace Erdos132.FiveColors

open Finset Erdos132.PlanarGram
open scoped Classical

private theorem edge_ends : ∀ i j : Fin 5, i ≠ j →
    edgeAt (edgeIndex i j) = (i,j) ∨ edgeAt (edgeIndex i j) = (j,i) := by decide
private theorem quartets_inj : ∀ i : Fin 5, Function.Injective (quads i) := by
  intro i
  change ∀ a b, quads i a = quads i b → a=b
  exact (by decide : ∀ (i : Fin 5) (a b : Fin 4), quads i a = quads i b → a=b) i
private theorem parts_inj : ∀ i : Fin 10, Function.Injective (partitions i) := by
  intro i
  exact (by decide : ∀ (i : Fin 10) (a b : Fin 5), partitions i a = partitions i b → a=b) i

private theorem all_six_false : ∀ a b c d e f : Bool,
    ((!a) && (!b) && (!c) && (!d) && (!e) && (!f)) = true →
    a=false ∧ b=false ∧ c=false ∧ d=false ∧ e=false ∧ f=false := by decide

/-- Six of the ten edges of five distinct planar points cannot share one
length when the other four edges all share that length or a second one. -/
theorem no_five_pattern (p : Fin 5 → Plane) (hp : Function.Injective p)
    (a b : ℝ) (ha : 0<a) (hb : 0<b) (f : Fin 10 → Bool)
    (light : ((univ : Finset (Fin 10)).filter (fun k => f k = true)).card ≤ 4)
    (lengths : ∀ k, dist (p (edgeAt k).1) (p (edgeAt k).2)^2 =
      if f k then b else a) : False := by
  let x := b/a
  have hx : 0<x := div_pos hb ha
  have raw (i j : Fin 5) (hne : i ≠ j) :
      sqDist (p i) (p j) = if f (edgeIndex i j) then b else a := by
    have h := lengths (edgeIndex i j)
    rcases edge_ends i j hne with ij | ji
    · simpa [ij,sqDist] using h
    · simpa [ji,sqDist,dist_comm (p j) (p i)] using h
  let w := fun i j => weight (f (edgeIndex i j)) x
  have scaled (i j : Fin 5) (h : i ≠ j) : sqDist (p i) (p j) = a*w i j := by
    rw [raw i j h]
    cases e : f (edgeIndex i j) <;> simp [w,weight,e,x,ha.ne'] <;> field_simp
  have legal (i : Fin 5) : constraint x (kind (quadShape f i)) := by
    let q := quads i
    have inj : Function.Injective q := quartets_inj i
    have hg := gram_at_scale p w ha scaled (q 0) (q 1) (q 2) (q 3)
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    apply constr_of_zero _ _ hx
    change factor x (shape _ _ _ _ _ _) = 0
    rw [← shape_eq]
    exact hg
  have atKind (s : Kind) (h : occurs f s) : constraint x s := by
    obtain ⟨i,hi⟩ := h
    simpa [hi] using legal i
  rcases exhaustive f light with ⟨k,hk⟩ | hOne | ⟨hQuad,hs⟩
  · let q := partitions k
    have inj : Function.Injective q := parts_inj k
    obtain ⟨e1,e2,e3,e4,e5,e6⟩ := all_six_false _ _ _ _ _ _ hk
    apply not_three_common p hp (a:=q 0) (b:=q 1) (c:=q 2) (d:=q 3) (e:=q 4)
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
      (R:=a) (S:=a)
    · rw [raw (q 0) (q 2) (inj.ne (by decide)), e1]
      rfl
    · rw [raw (q 0) (q 3) (inj.ne (by decide)), e2]
      rfl
    · rw [raw (q 0) (q 4) (inj.ne (by decide)), e3]
      rfl
    · rw [raw (q 1) (q 2) (inj.ne (by decide)), e4]
      rfl
    · rw [raw (q 1) (q 3) (inj.ne (by decide)), e5]
      rfl
    · rw [raw (q 1) (q 4) (inj.ne (by decide)), e6]
      rfl
  · exact atKind .one hOne
  · have hq : x^2-4*x+1=0 := atKind .quad hQuad
    rcases hs with h | h | h
    · have he : x=3 := atKind .three h
      rw [he] at hq
      norm_num at hq
    · have he : x=2 := atKind .two h
      rw [he] at hq
      norm_num at hq
    · have he : 2*x=1 := atKind .half h
      have he' : x=1/2 := by linarith
      rw [he'] at hq
      norm_num at hq

end Erdos132.FiveColors

#print axioms Erdos132.FiveColors.no_five_pattern
