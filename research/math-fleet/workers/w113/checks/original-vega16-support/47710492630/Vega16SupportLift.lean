import Vega13AllWeights
import Batteries.Tactic.OpenPrivate

namespace Vega16Weighted
open scoped Classical
open private vega13Adj vega13AdjB vega13Adj_iff_B vega13_match_eq_ite hom_pullback_sparse_half
  from OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1

set_option maxHeartbeats 0
set_option maxRecDepth 48000

abbrev Vertex := Fin 16
abbrev Host := Fin 5 ⊕ Fin 8

private def attaches (p t : Nat) : Bool :=
  decide (((t = 0 ∨ t = 3) ∧ p < 3) ∨
    ((t = 1 ∨ t = 4) ∧ 3 ≤ p ∧ p < 6) ∨ ((t = 2 ∨ t = 5) ∧ 6 ≤ p))

private def gadget (a b : Nat) : Bool :=
  decide ((a < 6 ∧ b < 6 ∧ ((a+1)%6=b ∨ (b+1)%6=a)) ∨
    (a=6 ∧ (b=0 ∨ b=2 ∨ b=4 ∨ b=7)) ∨ (b=6 ∧ (a=0 ∨ a=2 ∨ a=4 ∨ a=7)) ∨
    (a=7 ∧ (b=1 ∨ b=3 ∨ b=5 ∨ b=6)) ∨ (b=7 ∧ (a=1 ∨ a=3 ∨ a=5 ∨ a=6)))

/-- Original index-three Vega adjacency with the eight core vertices first. -/
def edge (a b : Vertex) : Bool :=
  if a.val < 8 then
    if b.val < 8 then decide (3 ≤ (b.val+8-a.val)%8 ∧ (b.val+8-a.val)%8 ≤ 5)
    else attaches a.val (b.val-8)
  else if b.val < 8 then attaches b.val (a.val-8)
  else gadget (a.val-8) (b.val-8)

private def supportMask : Nat → Nat
  | 0 => 7167
  | 1 => 11775
  | 2 => 14079
  | 3 => 27647
  | 4 => 31487
  | 5 => 38911
  | 6 => 40447
  | 7 => 51711
  | 8 => 54015
  | 9 => 57335
  | 10 => 57339
  | 11 => 59391
  | 12 => 61431
  | 13 => 61438
  | 14 => 63455
  | 15 => 63483
  | 16 => 64503
  | 17 => 64507
  | 18 => 64767
  | 19 => 65015
  | 20 => 65022
  | 21 => 65247
  | 22 => 65275
  | 23 => 65407
  | 24 => 65471
  | 25 => 65495
  | 26 => 65519
  | 27 => 65523
  | 28 => 65530
  | 29 => 65533
  | _ => 0

private def imageTable : Nat → List Nat
  | 0 => [0, 1, 10, 2, 3, 5, 4, 9, 5, 0, 0, 5, 0, 0, 0, 0]
  | 1 => [0, 6, 4, 8, 3, 2, 7, 1, 2, 0, 4, 2, 0, 4, 0, 0]
  | 2 => [5, 4, 9, 0, 1, 10, 2, 3, 0, 5, 0, 0, 5, 0, 0, 0]
  | 3 => [2, 3, 5, 4, 9, 0, 1, 10, 0, 2, 0, 0, 0, 5, 2, 0]
  | 4 => [0, 1, 10, 2, 3, 5, 4, 9, 0, 0, 0, 5, 0, 2, 2, 0]
  | 5 => [0, 1, 10, 2, 3, 5, 4, 9, 5, 0, 2, 0, 0, 0, 0, 2]
  | 6 => [2, 3, 5, 4, 9, 0, 1, 10, 0, 0, 5, 0, 2, 0, 0, 2]
  | 7 => [1, 0, 6, 4, 8, 3, 2, 7, 3, 0, 0, 5, 0, 0, 9, 10]
  | 8 => [3, 2, 7, 1, 0, 6, 4, 8, 0, 3, 0, 0, 5, 0, 10, 9]
  | 9 => [3, 3, 5, 0, 9, 0, 1, 10, 6, 2, 4, 1, 8, 0, 7, 4]
  | 10 => [0, 9, 0, 5, 3, 3, 10, 1, 8, 1, 4, 2, 6, 0, 7, 4]
  | 11 => [2, 3, 5, 4, 9, 0, 1, 10, 0, 2, 4, 0, 0, 5, 2, 0]
  | 12 => [5, 5, 3, 0, 10, 1, 0, 9, 1, 4, 2, 6, 0, 8, 4, 7]
  | 13 => [0, 6, 11, 8, 3, 5, 12, 9, 5, 1, 8, 7, 0, 10, 1, 4]
  | 14 => [5, 3, 8, 11, 6, 0, 9, 12, 1, 5, 10, 0, 7, 8, 4, 1]
  | 15 => [1, 10, 0, 3, 5, 5, 9, 0, 4, 1, 8, 0, 6, 2, 7, 4]
  | 16 => [3, 3, 5, 0, 9, 0, 1, 10, 1, 8, 0, 6, 2, 4, 4, 7]
  | 17 => [0, 9, 0, 5, 3, 3, 10, 1, 2, 6, 0, 8, 1, 4, 4, 7]
  | 18 => [2, 3, 5, 4, 9, 0, 1, 10, 0, 0, 5, 0, 2, 4, 0, 2]
  | 19 => [5, 5, 3, 0, 10, 1, 0, 9, 6, 0, 8, 1, 4, 2, 7, 4]
  | 20 => [0, 6, 11, 8, 3, 5, 12, 9, 7, 0, 10, 5, 1, 8, 4, 1]
  | 21 => [8, 3, 5, 12, 9, 0, 6, 11, 0, 10, 5, 1, 8, 7, 1, 4]
  | 22 => [1, 10, 0, 3, 5, 5, 9, 0, 0, 6, 2, 4, 1, 8, 4, 7]
  | 23 => [0, 1, 1, 2, 3, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11, 12]
  | 24 => [0, 0, 1, 2, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  | 25 => [1, 1, 0, 0, 4, 0, 3, 2, 5, 10, 9, 8, 7, 6, 11, 12]
  | 26 => [0, 1, 1, 2, 0, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  | 27 => [1, 1, 0, 0, 4, 4, 3, 2, 5, 10, 9, 8, 7, 6, 11, 12]
  | 28 => [0, 4, 0, 0, 1, 1, 2, 3, 10, 5, 6, 7, 8, 9, 12, 11]
  | 29 => [3, 0, 2, 1, 1, 0, 4, 4, 6, 5, 10, 9, 8, 7, 12, 11]
  | _ => []

private def omittedIndex : Nat → Nat
  | 0 => 10
  | 1 => 9
  | 2 => 8
  | 3 => 10
  | 4 => 8
  | 5 => 11
  | 6 => 9
  | 7 => 9
  | 8 => 8
  | 9 => 3
  | 10 => 2
  | 11 => 11
  | 12 => 3
  | 13 => 0
  | 14 => 5
  | 15 => 2
  | 16 => 3
  | 17 => 2
  | 18 => 8
  | 19 => 3
  | 20 => 0
  | 21 => 5
  | 22 => 2
  | 23 => 7
  | 24 => 6
  | 25 => 3
  | 26 => 4
  | 27 => 2
  | 28 => 0
  | 29 => 1
  | _ => 0

def inside (k : Fin 30) (v : Vertex) : Bool := (supportMask k.val).testBit v.val

def image (k : Fin 30) (v : Vertex) : Host :=
  let t := ((imageTable k.val)[v.val]?).getD 0
  if h : t < 5 then .inl ⟨t,h⟩ else .inr ⟨(t-5)%8,Nat.mod_lt _ (by decide)⟩

private def omitted (k : Fin 30) : Vertex := ⟨(omittedIndex k.val)%16,Nat.mod_lt _ (by decide)⟩

private theorem omitted_inactive : ∀ k : Fin 30, inside k (omitted k) = false := by
  decide +kernel

private theorem edge_table : ∀ (k : Fin 30) (u v : Vertex),
    inside k u = true → inside k v = true → edge u v = true →
      vega13AdjB (image k u) (image k v) = true := by
  decide +kernel

theorem original_edges (k : Fin 30) (u v : Vertex)
    (hu : inside k u = true) (hv : inside k v = true) (e : edge u v = true) :
    Vega13Weighted.OriginalAdj (image k u) (image k v) :=
  (vega13Adj_iff_B _ _).2 (edge_table k u v hu hv e)

/-- A sparse physical half for any nonnegative real weighting on any of the
thirty maximal Vega13-colourable supports of the original sixteen-vertex graph. -/
theorem sparse_half (k : Fin 30) (w : Vertex → ℝ) (hw : ∀ z, 0 ≤ w z)
    (norm : (∑ z, w z) = 1) (off : ∀ z, inside k z = false → w z = 0) :
    ∃ s : Vertex → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1/2 ∧
      25*(∑ x : Vertex, ∑ y : Vertex, if edge x y = true then s x*s y else 0) ≤ 1 := by
  classical
  let z₀ := omitted k
  let φ := image k
  let W : Host → ℝ := fun b => ∑ x ∈ Finset.univ.filter (fun x => x ≠ z₀ ∧ φ x = b), w x
  have zero : w z₀ = 0 := off _ (omitted_inactive k)
  have pos : ∀ b, 0 ≤ W b := fun b => Finset.sum_nonneg fun x _ => hw x
  have mass : (∑ b, W b) = 1 := by
    have erased : (∑ x : Vertex, w x) = ∑ x ∈ Finset.univ.erase z₀, w x := by
      symm
      refine Finset.sum_subset (Finset.erase_subset _ _) fun x _ hx => ?_
      have eq : x = z₀ := by
        by_contra h
        exact hx (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
      rw [eq,zero]
    rw [← norm,erased,← Finset.sum_fiberwise_of_maps_to (g := φ)
      (t := (Finset.univ : Finset Host)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr (by ext x; simp [Finset.mem_erase]) fun _ _ => rfl
  obtain ⟨t,box,total,cost⟩ := Vega13Weighted.allWeights W pos mass
  have hostCost : 25*(∑ a : Host, ∑ b : Host, if vega13Adj a b then t a*t b else 0) ≤ 1 := by
    convert cost using 2
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (vega13_match_eq_ite t a b).symm
  let R (x y : Vertex) : Prop := inside k x = true ∧ inside k y = true ∧ edge x y = true
  have maps : ∀ x y, x ≠ z₀ → y ≠ z₀ → R x y → vega13Adj (φ x) (φ y) := by
    intro x y _ _ h
    exact original_edges k x y h.1 h.2.1 h.2.2
  obtain ⟨s,hs,hm,he⟩ := hom_pullback_sparse_half R vega13Adj w hw z₀ φ maps ⟨t,box,total,hostCost⟩
  have vanishes (x : Vertex) (hx : inside k x = false) : s x=0 :=
    le_antisymm ((hs x).2.trans_eq (off x hx)) (hs x).1
  have same (x y : Vertex) : (if edge x y = true then s x*s y else 0) =
      (if R x y then s x*s y else 0) := by
    by_cases hx : inside k x = false
    · simp only [vanishes x hx,zero_mul,ite_self]
    by_cases hy : inside k y = false
    · simp only [vanishes y hy,mul_zero,ite_self]
    have ax : inside k x = true := by
      cases h : inside k x
      · exact False.elim (hx h)
      · rfl
    have ay : inside k y = true := by
      cases h : inside k y
      · exact False.elim (hy h)
      · rfl
    simp [R,ax,ay]
  refine ⟨s,hs,hm,?_⟩
  calc
    25*(∑ x : Vertex, ∑ y : Vertex, if edge x y = true then s x*s y else 0) =
        25*(∑ x : Vertex, ∑ y : Vertex, if R x y then s x*s y else 0) := by
          rw [show (∑ x : Vertex, ∑ y : Vertex, if edge x y = true then s x*s y else 0) =
            (∑ x : Vertex, ∑ y : Vertex, if R x y then s x*s y else 0) from
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => same x y]
    _ ≤ 1 := he

/-- Integral sparse halves for every nonempty finite graph mapping to a recorded support. -/
theorem every_mapped_graph {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (hn : 0 < Fintype.card X) (k : Fin 30) (f : X → Vertex)
    (covers : ∀ v, inside k (f v) = true) (forward : ∀ u v, G.Adj u v → edge (f u) (f v) = true) :
    ∃ T : Set X, 2*T.ncard+1 ≥ Fintype.card X ∧ 50*(G.induce T).edgeSet.ncard ≤ Fintype.card X^2 := by
  exact Vega13Weighted.sparseHalfForEveryMap G hn (fun v => image k (f v))
    (fun u v h => original_edges k _ _ (covers u) (covers v) (forward u v h))

end Vega16Weighted
#print axioms Vega16Weighted.original_edges
#print axioms Vega16Weighted.sparse_half
#print axioms Vega16Weighted.every_mapped_graph
