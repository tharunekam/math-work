import CanonicalForms
import CrownBasic
import ThresholdPartition
import GreedyCrownCap

namespace W22Vega13

open scoped BigOperators

/- The numerical cell index orders pairs as (0,1),(0,4),(1,2),(2,3),(3,4).
The underlying cyclic templates use indices 0,4,1,2,3 in this order. -/
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3

noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x

noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)

def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50

/-- The exact target follows from the 32 closed complement cells. The
positive pair/crown regions are proved here using the checked constructor. -/
theorem h2_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H2 := by
  apply h2_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)

#print axioms h2_of_all_complement_cells

end W22Vega13

/-! The numerical five-bit outer regions have exactly the linear forms
implied by the canonical two-way branch in OuterPartition. -/
namespace W22Vega13.OuterForms

open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge

def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z

theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))

theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _

theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]

def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)

def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)

theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]

#print axioms region_value_nonneg

end W22Vega13.OuterForms

namespace W22Vega13

abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs

theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h

theorem h2_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H2 := by
  apply h2_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h

#print axioms h2_of_all_strong_cells
end W22Vega13

namespace W22Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate

def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones

theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]

#print axioms threshold_value
end W22Vega13.OuterForms

/-! One proof for the complete complement cells 18 and 19: their first four
linear inequalities already force a sparse half on the support consisting of
three isolated vertices and the single edge p2--p4. -/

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

private theorem cell19_bound
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℝ)
    (htotal : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 1)
    (hP : 1 / 2 < x0 + (x1 + (x2 + (x3 + x4))))
    (hJ : x3 + x4 + x5 + x8 < 2 / 5)
    (h01_available : x0+x1+x6+x7+x9+x10+x11+x12 ≤ 1 / 2)
    (h04_mass : x0+x4 ≤ 11 / 50) (h12_mass : x1+x2 ≤ 11 / 50)
    (h23_available : x2+x3+x5+x7+x8+x10+x11+x12 ≤ 1 / 2)
    (sym10 : x6 ≤ x5) (sym43 : x9 ≤ x8) :
    11 / 50 ≤ x3+x5+x8 := by
  have hf14 : 0 ≤ 2 - 5 * (x3 + x4 + x5 + x8) := by
    linarith only [hJ]
  have hf34 := sub_nonneg.mpr sym10
  have hf36 := sub_nonneg.mpr sym43
  have hf37 : 0 ≤ 2 * (x0 + x1 + x2 + x3 + x4) - 1 := by
    linarith only [hP]
  have hf38 : 0 ≤ 1 - 2 * (x0 + x1 + x6 + x7 + x9 +
      x10 + x11 + x12) := by linarith only [h01_available]
  have hf39 : 0 ≤ 11 - 50 * (x0 + x4) := by linarith only [h04_mass]
  have hf40 : 0 ≤ 11 - 50 * (x1 + x2) := by linarith only [h12_mass]
  have hf41 : 0 ≤ 1 - 2 * (x2 + x3 + x5 + x7 + x8 +
      x10 + x11 + x12) := by linarith only [h23_available]
  linear_combination (norm := (ring_nf; norm_num)) (1/5 : ℝ) * hf14 + hf34 + hf36 +
    (1/2 : ℝ) * hf37 + (1/2 : ℝ) * hf38 + (1/25 : ℝ) * hf39 +
    (1/25 : ℝ) * hf40 + (1/2 : ℝ) * hf41 + 2 * htotal.symm

private theorem cell19_cost (u : ℝ) (hl : 11/50 ≤ u) (hu : u ≤ 1/2) : (1/2-u)^2/2 ≤ 1/25 := by
  nlinarith only [mul_nonneg (show 0 ≤ u-11/50 by linarith only [hl])
    (show 0 ≤ 1/2-u by linarith only [hu]), hl, hu]

/-- One induced 5-vertex graph construction for strengthened cells
2, 3, 10, 16, 17, 18, 19, and 26. Only two real inequalities depend on the cell. -/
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

#print axioms sparse_half_support316

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem sparse_half_cells18_19 (w : Vertex → ℝ) (ha : Admissible w)
    (h01_available :
      w (p 0) + w (p 1) + w (t 1) + w (t 2) + w (t 4) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (h04_mass : w (p 0) + w (p 4) ≤ 11 / 50)
    (h12_mass : w (p 1) + w (p 2) ≤ 11 / 50)
    (h23_available :
      w (p 2) + w (p 3) + w (t 0) + w (t 2) + w (t 3) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2) :
    SparseHalf w := by
  have htotal := ha.mass
  rw [sum_weights] at htotal
  have hP : 1 / 2 < w (p 0) + (w (p 1) + (w (p 2) + (w (p 3) + w (p 4)))) := by
    have h1 : (0 : Fin 4).succ = (1 : Fin 5) := by decide
    have h2 : (0 : Fin 3).succ.succ = (2 : Fin 5) := by decide
    have h3 : (0 : Fin 2).succ.succ.succ = (3 : Fin 5) := by decide
    have h4 : (0 : Fin 1).succ.succ.succ.succ = (4 : Fin 5) := by decide
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, h1, h2, h3, h4] using ha.pentagon
  have hJ := ha.independent (independentSet 1) (independentSet_independent 1)
  change (∑ x ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w x) < 2/5 at hJ
  rw [cell19_J_sum] at hJ
  apply sparse_half_support316 w ha
  · exact cell19_bound (w (p 0)) (w (p 1)) (w (p 2)) (w (p 3)) (w (p 4))
      (w (t 0)) (w (t 1)) (w (t 2)) (w (t 3)) (w (t 4)) (w (t 5))
      (w (t 6)) (w (t 7)) htotal hP hJ h01_available h04_mass h12_mass
      h23_available ha.sym10 ha.sym43
  · linarith only [htotal,h01_available]

theorem sparse_half_cell18 (w : Vertex → ℝ) (ha : Admissible w)
    (h01_available :
      w (p 0) + w (p 1) + w (t 1) + w (t 2) + w (t 4) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (h04_mass : w (p 0) + w (p 4) ≤ 11 / 50)
    (h12_mass : w (p 1) + w (p 2) ≤ 11 / 50)
    (h23_available :
      w (p 2) + w (p 3) + w (t 0) + w (t 2) + w (t 3) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (_h34_mass : w (p 3) + w (p 4) ≤ 11 / 50) :
    SparseHalf w :=
  sparse_half_cells18_19 w ha h01_available h04_mass h12_mass h23_available

theorem sparse_half_cell19 (w : Vertex → ℝ) (ha : Admissible w)
    (h01_available :
      w (p 0) + w (p 1) + w (t 1) + w (t 2) + w (t 4) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (h04_mass : w (p 0) + w (p 4) ≤ 11 / 50)
    (h12_mass : w (p 1) + w (p 2) ≤ 11 / 50)
    (h23_available :
      w (p 2) + w (p 3) + w (t 0) + w (t 2) + w (t 3) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (_h34_available :
      w (p 3) + w (p 4) + w (t 0) + w (t 3) + w (t 6) + w (t 7) ≤ 1 / 2) :
    SparseHalf w :=
  sparse_half_cells18_19 w ha h01_available h04_mass h12_mass h23_available

#print axioms sparse_half_cells18_19
#print axioms sparse_half_cell18
#print axioms sparse_half_cell19

end W22Vega13

/-! A linear sufficient condition for the greedy weighted sparse-half cost. -/
namespace W22Vega13

/-- Homogeneous exact tangent: the integer-parameter expression is a
supporting halfspace for the greedy energy margin on a nonnegative first side.
Only k>0 is necessary; d may be any real number. -/
theorem greedy_tangent_cap (S u a k d : ℝ) (hk : 0 < k) (ha : 0 ≤ a)
    (ht : 0 ≤ 50*k^2*u + (50*k^2-d^2)*a + (2*k*d-25*k^2)*S) :
    25*a*(S-2*u-2*a) ≤ S^2 := by
  have identity : k^2 * (S^2-25*a*(S-2*u-2*a)) =
      (k*S-d*a)^2 + a*(50*k^2*u+(50*k^2-d^2)*a+(2*k*d-25*k^2)*S) := by ring
  have hn := add_nonneg (sq_nonneg (k*S-d*a)) (mul_nonneg ha ht)
  rw [← identity] at hn
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sq_pos_of_pos hk)).mp hn)

#print axioms greedy_tangent_cap
/-- Exact normalized shape consumed by sparse_half_of_bipartite_pattern. -/
theorem greedy_tangent_cap_one (u a k d : ℝ) (hk : 0 < k) (ha : 0 ≤ a)
    (ht : 0 ≤ 50*k^2*u+(50*k^2-d^2)*a+(2*k*d-25*k^2)) :
    25*(2*a*(1/2-u-a)) ≤ 1 := by
  calc
    25*(2*a*(1/2-u-a)) = 25*a*(1-2*u-2*a) := by ring
    _ ≤ (1 : ℝ)^2 := greedy_tangent_cap 1 u a k d hk ha (by simpa only [mul_one] using ht)
    _ = 1 := by ring

#print axioms greedy_tangent_cap_one
end W22Vega13

namespace W22Vega13
open scoped BigOperators

/-- An induced bipartite support plus the two linear certificates (capacity
and one rational tangent) produces an actual sparse half. -/
theorem sparse_half_of_greedy_tangent
    (w : Vertex → ℝ) (hw : Admissible w) (I A B : Finset Vertex)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ Adj x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ Adj x y)
    (hcover : 1/2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (k d : ℝ) (hk : 0 < k)
    (ht : 0 ≤ 50*k^2*(∑ x ∈ I, w x) + (50*k^2-d^2)*(∑ x ∈ A, w x) +
      (2*k*d-25*k^2)) : SparseHalf w := by
  apply sparse_half_of_bipartite_pattern w hw I A B hIA hIB hAB hI hA hB hcover
  have ha : 0 ≤ ∑ x ∈ A, w x := Finset.sum_nonneg fun x _ => hw.nonneg x
  exact greedy_tangent_cap_one _ _ k d hk ha ht

#print axioms sparse_half_of_greedy_tangent
end W22Vega13

/-! A graph-independent linear certificate interface to the one support used
in eight cells. The surrounding assembler supplies any valid ordered context;
this theorem does not assume a new shape or ordering for the global cell API. -/

namespace W22Vega13.CrownRows
open QuadraticCertificate GraphMatrixBridge OuterForms CanonicalForms

def iso : Linear 13 := plus (plus (massAt (p 3)) (massAt (t 0))) (massAt (t 3))
def support : Linear 13 := plus (plus iso (massAt (p 2))) (massAt (p 4))
def lower : Linear 13 := scaledDiff 50 11 iso ones
def capacity : Linear 13 := scaledDiff 2 1 support ones

/-- Positive integer scaling is harmless when a sparse Farkas row is cleared
of its common denominator. -/
theorem checked_nonneg (ctx : Context 13) (w : Vertex → ℝ) (hw : Admissible w)
    (valid : Valid ctx (coordinates w)) (weights : List ℕ) (d : ℕ) (hd : 0 < d)
    (target : Linear 13)
    (hc : checkImplication ctx weights (times (d : ℤ) target) = true) :
    0 ≤ evalLinear target (coordinates w) := by
  have hh := checkImplication_sound ctx weights (times (d : ℤ) target) (coordinates w)
    (fun i => hw.nonneg (indexEquiv.symm i)) valid hc
  rw [eval_times] at hh
  have hd' : (0 : ℝ) < (d : ℤ) := by exact_mod_cast hd
  exact (mul_nonneg_iff_of_pos_left hd').mp hh

/-- Two independently checked nonnegative linear forms suffice. -/
theorem sparse_half_of_checked_rows (ctx : Context 13) (w : Vertex → ℝ)
    (hw : Admissible w) (valid : Valid ctx (coordinates w))
    (wl wc : List ℕ) (dl dc : ℕ) (hdl : 0 < dl) (hdc : 0 < dc)
    (hl : checkImplication ctx wl (times (dl : ℤ) lower) = true)
    (hc : checkImplication ctx wc (times (dc : ℤ) capacity) = true) :
    SparseHalf w := by
  have h1 := checked_nonneg ctx w hw valid wl dl hdl lower hl
  have h2 := checked_nonneg ctx w hw valid wc dc hdc capacity hc
  simp only [lower,capacity,iso,support,eval_scaledDiff,eval_plus,eval_massAt,
    eval_ones,hw.mass,Int.cast_ofNat,Int.cast_one,mul_one] at h1 h2
  exact sparse_half_support316 w hw (by linarith only [h1]) (by linarith only [h2])

#print axioms checked_nonneg
#print axioms sparse_half_of_checked_rows
end W22Vega13.CrownRows

namespace W22Vega13.CrownRows
open QuadraticCertificate GraphMatrixBridge OuterForms CanonicalForms

def branchRows (n : ℕ) : Context 13 :=
  (List.finRange 5).map fun i => ⟨region (bits n i) i, false⟩

def positiveRows (n : ℕ) : Context 13 :=
  ((List.finRange 5).filter (bits n)).map fun i => ⟨lowerThreshold i, false⟩

def crownContext (n : ℕ) : Context 13 :=
  baseContext ++ (branchRows n ++ positiveRows n)

theorem crownContext_valid (n : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits n) w) : Valid (crownContext n) (coordinates w) := by
  intro c hc
  change c ∈ baseContext ++ (branchRows n ++ positiveRows n) at hc
  rcases List.mem_append.mp hc with hbase | hextra
  · exact base_valid w hw c hbase
  · rcases List.mem_append.mp hextra with hb | hp
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      simpa only [Holds, Bool.false_eq_true, if_false] using
        region_value_nonneg w hw (bits n) (strongCell_broad h) i
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      simpa only [Holds, Bool.false_eq_true, if_false] using
        threshold_value w hw (bits n) h i (List.mem_filter.mp hi).2

def rowTerms : ℕ → List (ℕ × ℕ)
  | 0 => [(16,30), (23,30), (28,30), (34,500), (36,500), (39,10), (40,7), (41,250), (43,10)]
  | 1 => [(34,50), (36,50), (38,1), (41,25), (43,1)]
  | 2 => [(4,5), (14,1)]
  | 3 => [(18,30), (20,30), (30,30), (34,500), (36,500), (39,7), (40,10), (41,250), (43,10)]
  | 4 => [(16,40), (24,10), (32,10), (34,50), (36,50), (40,4), (41,125), (42,2), (44,3)]
  | 5 => [(34,50), (36,50), (38,1), (41,25), (44,1)]
  | 6 => [(24,30), (32,30), (38,25), (39,4), (40,4), (43,7)]
  | 7 => [(38,1)]
  | 8 => [(16,140), (18,20), (20,20), (30,20), (38,225), (40,16), (41,350), (42,7), (43,2), (45,7)]
  | _ => []

def rowWeights (r : ℕ) : List ℕ :=
  (List.range 48).map fun i => (rowTerms r).foldl (fun t z => if z.1 = i then t + z.2 else t) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_half_strong_cell02 (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits 2) w) : SparseHalf w := by
  exact sparse_half_of_checked_rows (crownContext 2) w hw (crownContext_valid 2 w hw h)
    (rowWeights 0) (rowWeights 1) 13 25 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms sparse_half_strong_cell02

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_half_strong_cell03 (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits 3) w) : SparseHalf w := by
  exact sparse_half_of_checked_rows (crownContext 3) w hw (crownContext_valid 3 w hw h)
    (rowWeights 3) (rowWeights 1) 13 25 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms sparse_half_strong_cell03

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_half_strong_cell10 (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits 10) w) : SparseHalf w := by
  exact sparse_half_of_checked_rows (crownContext 10) w hw (crownContext_valid 10 w hw h)
    (rowWeights 4) (rowWeights 5) 2 25 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms sparse_half_strong_cell10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_half_strong_cell16 (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits 16) w) : SparseHalf w := by
  exact sparse_half_of_checked_rows (crownContext 16) w hw (crownContext_valid 16 w hw h)
    (rowWeights 6) (rowWeights 7) 4 1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms sparse_half_strong_cell16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_half_strong_cell17 (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits 17) w) : SparseHalf w := by
  exact sparse_half_of_checked_rows (crownContext 17) w hw (crownContext_valid 17 w hw h)
    (rowWeights 6) (rowWeights 7) 4 1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms sparse_half_strong_cell17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_half_strong_cell18 (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits 18) w) : SparseHalf w := by
  exact sparse_half_of_checked_rows (crownContext 18) w hw (crownContext_valid 18 w hw h)
    (rowWeights 6) (rowWeights 7) 4 1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms sparse_half_strong_cell18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_half_strong_cell19 (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits 19) w) : SparseHalf w := by
  exact sparse_half_of_checked_rows (crownContext 19) w hw (crownContext_valid 19 w hw h)
    (rowWeights 6) (rowWeights 7) 4 1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms sparse_half_strong_cell19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sparse_half_strong_cell26 (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits 26) w) : SparseHalf w := by
  exact sparse_half_of_checked_rows (crownContext 26) w hw (crownContext_valid 26 w hw h)
    (rowWeights 8) (rowWeights 7) 11 1 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms sparse_half_strong_cell26

end W22Vega13.CrownRows
