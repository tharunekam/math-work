import StrongContext
import AffineCapacity

namespace W22Vega13
open scoped BigOperators
private def cell19I : Finset Vertex := {p 3, t 0, t 3}
private def cell19A : Finset Vertex := {p 2}
private def cell19B : Finset Vertex := {p 4}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem cell19_graph :
    Disjoint cell19I cell19A ∧ Disjoint cell19I cell19B ∧ Disjoint cell19A cell19B ∧
    (∀ x ∈ cell19I, ∀ y ∈ cell19I ∪ cell19A ∪ cell19B, ¬ Adj x y) ∧
    (∀ x ∈ cell19A, ∀ y ∈ cell19A, ¬ Adj x y) ∧
    (∀ x ∈ cell19B, ∀ y ∈ cell19B, ¬ Adj x y) := by
  have hi0 : cell19I ⊆ independentSet 0 := by decide
  have hi1 : cell19I ⊆ independentSet 1 := by decide
  have ha0 : cell19A ⊆ independentSet 0 := by decide
  have hb1 : cell19B ⊆ independentSet 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx ha
    have he : x = p 2 := Finset.mem_singleton.mp ha
    exact (by decide : p 2 ∉ cell19I) (he ▸ hx)
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    have he : x = p 4 := Finset.mem_singleton.mp hb
    exact (by decide : p 4 ∉ cell19I) (he ▸ hx)
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    have he : x = p 4 := Finset.mem_singleton.mp hb
    exact (by decide : p 4 ∉ cell19A) (he ▸ hx)
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact independentSet_independent 0 x (hi0 hx) y (hi0 hy)
      · exact independentSet_independent 0 x (hi0 hx) y (ha0 hy)
    · exact independentSet_independent 1 x (hi1 hx) y (hb1 hy)
  · exact fun x hx y hy => independentSet_independent 0 x (ha0 hx) y (ha0 hy)
  · exact fun x hx y hy => independentSet_independent 1 x (hb1 hx) y (hb1 hy)

private theorem cell19_I_sum (w : Vertex → ℝ) :
    (∑ z ∈ cell19I, w z) = w (p 3) + w (t 0) + w (t 3) := by
  unfold cell19I
  rw [Finset.sum_insert (by decide : p 3 ∉ ({t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : t 0 ∉ ({t 3} : Finset Vertex)),
      Finset.sum_singleton]
  ring

private theorem cell19_J_sum (w : Vertex → ℝ) :
    (∑ z ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w z) =
      w (p 3) + w (p 4) + w (t 0) + w (t 3) := by
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4, t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : p 4 ∉ ({t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : t 0 ∉ ({t 3} : Finset Vertex)),
      Finset.sum_singleton]
  ring

private theorem cell19_cost (u : ℝ) (hl : 11/50 ≤ u) (hu : u ≤ 1/2) : (1/2-u)^2/2 ≤ 1/25 := by
  nlinarith only [mul_nonneg (show 0 ≤ u-11/50 by linarith only [hl])
    (show 0 ≤ 1/2-u by linarith only [hu]), hl, hu]

theorem sparse_half_support316 (w : Vertex → ℝ) (ha : Admissible w)
    (hlarge : 11/50 ≤ w (p 3) + w (t 0) + w (t 3))
    (hcover : 1/2 ≤ w (p 3) + w (t 0) + w (t 3) + w (p 2) + w (p 4)) :
    SparseHalf w := by
  have hi := ha.independent (independentSet 1) (independentSet_independent 1)
  change (∑ x ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w x) < 2/5 at hi
  rw [cell19_J_sum] at hi
  have hup : (∑ x ∈ cell19I, w x) ≤ 1/2 := by
    rw [cell19_I_sum]
    linarith only [hi, ha.nonneg (p 4)]
  have hlo : 11/50 ≤ ∑ x ∈ cell19I, w x := by rwa [cell19_I_sum]
  have hc : 1/2 ≤ (∑ x ∈ cell19I, w x) + (∑ x ∈ cell19A, w x) +
      (∑ x ∈ cell19B, w x) := by
    simpa only [cell19_I_sum, cell19A, cell19B, Finset.sum_singleton] using hcover
  obtain ⟨hIA,hIB,hAB,hI,hA,hB⟩ := cell19_graph
  exact scaled_crown_sparse_half Adj adj_symm w ha.nonneg cell19I cell19A cell19B
    hIA hIB hAB hI hA hB hup hc (cell19_cost _ hlo hup)

end W22Vega13

namespace W22Vega13.CrownDispatch
open QuadraticCertificate GraphMatrixBridge OuterForms CanonicalForms
def iso := plus (plus (massAt (p 3)) (massAt (t 0))) (massAt (t 3))
def support := plus (plus iso (massAt (p 2))) (massAt (p 4))
def lower := scaledDiff 50 11 iso ones
def capacity := scaledDiff 2 1 support ones
def row : ℕ → ℕ × List (ℕ × ℕ)
  | 0 => (13,[(30,16),(30,23),(30,28),(500,34),(500,36),(10,39),(7,40),(250,41),(10,43)])
  | 1 => (25,[(50,34),(50,36),(1,38),(25,41),(1,43)])
  | 2 => (13,[(30,18),(30,20),(30,30),(500,34),(500,36),(7,39),(10,40),(250,41),(10,43)])
  | 3 => (2,[(40,16),(10,24),(10,32),(50,34),(50,36),(4,40),(125,41),(2,42),(3,44)])
  | 4 => (25,[(50,34),(50,36),(1,38),(25,41),(1,44)])
  | 5 => (4,[(30,24),(30,32),(25,38),(4,39),(4,40),(7,43)])
  | 6 => (1,[(1,38)])
  | 7 => (11,[(140,16),(20,18),(20,20),(20,30),(225,38),(16,40),(350,41),(7,42),(2,43),(7,45)])
  | _ => (0,[])
def route : Fin 8 → ℕ × ℕ × ℕ := ![(2,0,1),(3,2,1),(10,3,4),(16,5,6),(17,5,6),(18,5,6),(19,5,6),(26,7,6)]
def cell (i : Fin 8) := (route i).1
def witness (i : Fin 8) (r : ℕ) : AffineCapacity.Implication (StrongContext.rows (cell i)).length :=
  ⟨(row r).1,(row r).2.filterMap fun z =>
    if h : z.2 < (StrongContext.rows (cell i)).length then some (z.1,⟨z.2,h⟩) else none⟩
def ok (i : Fin 8) : Bool :=
  AffineCapacity.checkRow (StrongContext.form (cell i)) lower (witness i (route i).2.1) &&
  AffineCapacity.checkRow (StrongContext.form (cell i)) capacity (witness i (route i).2.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checked (i : Fin 8) : ok i = true := by
  revert i
  decide +kernel
theorem eight (i : Fin 8) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits (cell i)) w) : SparseHalf w := by
  have hpair := Bool.and_eq_true_iff.mp (checked i)
  have hf := StrongContext.valid (cell i) w hw h
  have hx : ∀ j, 0 ≤ coordinates w j := fun j => hw.nonneg (indexEquiv.symm j)
  have hu := AffineCapacity.checkRow_sound (StrongContext.form (cell i)) lower
    (witness i (route i).2.1) (coordinates w) hx hf hpair.1
  have hc := AffineCapacity.checkRow_sound (StrongContext.form (cell i)) capacity
    (witness i (route i).2.2) (coordinates w) hx hf hpair.2
  simp only [lower,capacity,support,iso,eval_scaledDiff,eval_plus,eval_massAt,
    eval_ones,hw.mass,Int.cast_ofNat,Int.cast_one,mul_one] at hu hc
  exact sparse_half_support316 w hw (by linarith only [hu]) (by linarith only [hc])
end W22Vega13.CrownDispatch

#print axioms W22Vega13.CrownDispatch.eight
