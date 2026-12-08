import Init

/-!
# A sparse half in an apex-deleted Vega graph

The vertices are numbered 0 through 13. Each nonnegative integer capacity
`w i` represents the rational weight `w i / n`, where `n` is the
positive total capacity. A half is stored as fourteen nonnegative integer
numerators and a common positive scale. Its entries sum to one half after
division by the scale. The capacity inequalities are cross-multiplied.
The graph is undirected. Multiplying the sum over its 34 unordered edges
by 50 gives the ordered-energy condition with bound 1/25.

The sixteen cells partition the possible weight of vertex 8. Each cell
has a fixed rational half. The capacity proof adds explicit nonnegative
multiples of the independent-set, normalization, core and cell bounds.
The kernel evaluates the mass and energy of each fixed half.
-/

namespace VegaBandIntegral
set_option maxRecDepth 40000
set_option maxHeartbeats 0

abbrev W := Nat → Int
def edges : List (Nat × Nat) := [(0,3),(0,4),(0,5),(0,8),(0,11),(1,4),(1,5),(1,6),(1,8),(1,11),(2,5),(2,6),(2,7),(2,8),(2,11),(3,6),(3,7),(3,9),(3,12),(4,7),(4,9),(4,12),(5,9),(5,12),(6,10),(6,13),(7,10),(7,13),(8,9),(8,13),(9,10),(10,11),(11,12),(12,13)]
def independent (mask : Nat) : Bool := edges.all fun (i,j) => !(mask.testBit i && mask.testBit j)
def weighted (mask : Nat) (w : W) : Int := (if mask.testBit 0 then w 0 else 0) + (if mask.testBit 1 then w 1 else 0) + (if mask.testBit 2 then w 2 else 0) + (if mask.testBit 3 then w 3 else 0) + (if mask.testBit 4 then w 4 else 0) + (if mask.testBit 5 then w 5 else 0) + (if mask.testBit 6 then w 6 else 0) + (if mask.testBit 7 then w 7 else 0) + (if mask.testBit 8 then w 8 else 0) + (if mask.testBit 9 then w 9 else 0) + (if mask.testBit 10 then w 10 else 0) + (if mask.testBit 11 then w 11 else 0) + (if mask.testBit 12 then w 12 else 0) + (if mask.testBit 13 then w 13 else 0)
structure Half where
  scale : Int
  numer : List Int
def Half.atV (h : Half) (i : Nat) := h.numer[i]?.getD 0
def Half.valid (h : Half) : Prop :=
  0 < h.scale ∧ h.numer.length = 14 ∧ (h.numer.all (fun u => decide (0 ≤ u))) = true ∧
  2 * h.numer.sum = h.scale ∧
  50 * (edges.map fun (i,j) => h.atV i * h.atV j).sum ≤ h.scale * h.scale
instance (h : Half) : Decidable h.valid := by unfold Half.valid; infer_instance
def Half.fits (h : Half) (w : W) (n : Int) : Prop :=
  h.atV 0 * n ≤ h.scale * w 0 ∧ h.atV 1 * n ≤ h.scale * w 1 ∧ h.atV 2 * n ≤ h.scale * w 2 ∧ h.atV 3 * n ≤ h.scale * w 3 ∧ h.atV 4 * n ≤ h.scale * w 4 ∧ h.atV 5 * n ≤ h.scale * w 5 ∧ h.atV 6 * n ≤ h.scale * w 6 ∧ h.atV 7 * n ≤ h.scale * w 7 ∧ h.atV 8 * n ≤ h.scale * w 8 ∧ h.atV 9 * n ≤ h.scale * w 9 ∧ h.atV 10 * n ≤ h.scale * w 10 ∧ h.atV 11 * n ≤ h.scale * w 11 ∧ h.atV 12 * n ≤ h.scale * w 12 ∧ h.atV 13 * n ≤ h.scale * w 13
def HasHalf (w : W) (n : Int) : Prop := ∃ h : Half, h.valid ∧ h.fits w n
private structure Bounds (w : W) (n : Int) : Prop where
  nonneg : ∀ i, i < 14 → 0 ≤ w i
  n_nonneg : 0 ≤ n
  total : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 = n
  core : n ≤ 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)
  h0 : 31 * (w 3 + w 4 + w 5 + w 8 + w 10) ≤ 11 * n
  h1 : 31 * (w 3 + w 4 + w 5 + w 8 + w 11) ≤ 11 * n
  h2 : 31 * (w 4 + w 5 + w 6 + w 8 + w 11) ≤ 11 * n
  h3 : 31 * (w 5 + w 6 + w 7 + w 8 + w 11) ≤ 11 * n
  h4 : 31 * (w 6 + w 7 + w 9 + w 11) ≤ 11 * n
  h5 : 31 * (w 6 + w 7 + w 8 + w 12) ≤ 11 * n
  h6 : 31 * (w 0 + w 1 + w 2 + w 9 + w 12) ≤ 11 * n
  h7 : 31 * (w 0 + w 1 + w 7 + w 9 + w 12) ≤ 11 * n
  h8 : 31 * (w 0 + w 6 + w 7 + w 9 + w 12) ≤ 11 * n
  h9 : 31 * (w 0 + w 1 + w 2 + w 10 + w 12) ≤ 11 * n
  h10 : 31 * (w 8 + w 10 + w 12) ≤ 11 * n
  h11 : 31 * (w 0 + w 1 + w 2 + w 9 + w 13) ≤ 11 * n
  h12 : 31 * (w 0 + w 1 + w 2 + w 10 + w 13) ≤ 11 * n
  h13 : 31 * (w 1 + w 2 + w 3 + w 10 + w 13) ≤ 11 * n
  h14 : 31 * (w 2 + w 3 + w 4 + w 10 + w 13) ≤ 11 * n
  h15 : 31 * (w 3 + w 4 + w 5 + w 10 + w 13) ≤ 11 * n
  h16 : 31 * (w 3 + w 4 + w 5 + w 11 + w 13) ≤ 11 * n
  h17 : 31 * (w 9 + w 11 + w 13) ≤ 11 * n

private def v0 : Half := ⟨620, [0,0,0,35,38,38,1,0,30,0,69,69,0,30]⟩
private theorem cell0 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 0*n ≤ 1*w 8) (_hi : 20*w 8 ≤ 1*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v0, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 620*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 620*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 620*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 35*n ≤ 620*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 38*n ≤ 620*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 10 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 10 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 10 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 10 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 10 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 10 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 10 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 10 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 930 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 38*n ≤ 620*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 10 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 10 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 10 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 10 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 10 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 10 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 10 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 10 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 930 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1*n ≤ 620*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 20 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 20 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 20 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 20 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 20 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 20 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 20 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 20 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 62 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 1860 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 37 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 620*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 30*n ≤ 620*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 1 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 1 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 1 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 1 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 1 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 1 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 1 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 1 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 1 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 1 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 1 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 124 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega
  · change 0*n ≤ 620*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 69*n ≤ 620*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 20 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 20 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 20 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 20 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 20 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 20 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 20 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 20 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 1860 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 69*n ≤ 620*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 20 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 20 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 20 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 20 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 20 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 20 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 20 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 20 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 1860 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 620*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 30*n ≤ 620*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 1 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 1 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 1 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 1 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 1 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 1 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 1 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 1 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 1 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 1 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 1 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 124 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega

private def v1 : Half := ⟨18600, [0,0,412,1050,1100,954,0,0,930,0,1977,1977,0,900]⟩
private theorem cell1 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 1*n ≤ 20*w 8) (_hi : 200*w 8 ≤ 11*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v1, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 412*n ≤ 18600*w 2
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 150 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 150 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 450 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 450 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 450 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 450 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 150 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 2325 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 27900 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 319 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (t12))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 954*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 9300 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 6
    have e := h.nonneg 6 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 930*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1977*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1977*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 1 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 1 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 1 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 1 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 1 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 1 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 1 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 1 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 1 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 1 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 1 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 124 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega

private def v2 : Half := ⟨18600, [0,0,559,1050,1100,900,0,0,1023,0,1884,1884,0,900]⟩
private theorem cell2 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 11*n ≤ 200*w 8) (_hi : 50*w 8 ≤ 3*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v2, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 559*n ≤ 18600*w 2
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 300 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 300 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 900 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 300 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 900 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 900 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 300 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 900 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 300 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 300 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 4650 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 55800 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 491 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (t12))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 6
    have e := h.nonneg 6 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1023*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1884*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 50 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 50 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 50 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 50 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 4650 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1884*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 50 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 50 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 50 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 50 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 4650 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 1 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 1 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 1 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 1 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 1 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 1 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 1 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 1 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 1 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 1 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 1 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 124 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega

private def v3 : Half := ⟨18600, [0,0,0,1050,1100,900,652,0,1116,0,1791,1791,0,900]⟩
private theorem cell3 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 3*n ≤ 50*w 8) (_hi : 200*w 8 ≤ 13*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v3, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 652*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 112 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1116*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1791*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1791*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 1 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 1 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 1 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 1 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h4) (show (0:Int) ≤ 1 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 1 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 1 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 1 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 1 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 1 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 1 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 124 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega

private def v4 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1209,0,1698,1698,0,909]⟩
private theorem cell4 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 13*n ≤ 200*w 8) (_hi : 100*w 8 ≤ 7*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v4, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 50 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 50 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1209*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1698*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 9300 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1698*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 9300 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 909*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 400 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 600 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 600 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 600 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 600 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 200 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 600 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 600 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 3100 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 49600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v5 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1302,0,1605,1605,0,1002]⟩
private theorem cell5 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 7*n ≤ 100*w 8) (_hi : 40*w 8 ≤ 3*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v5, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1302*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1605*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 40 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 40 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 40 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 40 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 40 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 40 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 40 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 40 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 3720 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1605*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 40 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 40 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 40 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 40 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 40 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 40 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 40 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 40 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 3720 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1002*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 300 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 300 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 300 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 300 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 100 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 300 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 300 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 1550 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 24800 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v6 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1395,0,1512,1512,0,1095]⟩
private theorem cell6 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 3*n ≤ 40*w 8) (_hi : 25*w 8 ≤ 2*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v6, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1395*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1512*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 25 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 25 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 25 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 25 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 25 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 25 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 25 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 25 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 2325 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1512*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 25 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 25 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 25 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 25 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 25 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 25 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 25 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 25 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 2325 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1095*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 40 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 80 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 120 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 120 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 40 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 120 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 120 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 40 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 40 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 120 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 120 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 620 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 9920 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v7 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1488,0,1419,1419,0,1188]⟩
private theorem cell7 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 2*n ≤ 25*w 8) (_hi : 200*w 8 ≤ 17*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v7, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1488*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1419*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1419*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1188*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 50 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 50 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 150 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 62 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 12400 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v8 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1581,0,1326,1326,0,1281]⟩
private theorem cell8 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 17*n ≤ 200*w 8) (_hi : 100*w 8 ≤ 9*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v8, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1581*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1326*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 9300 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1326*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 9300 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1281*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 400 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 600 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 600 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 600 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 600 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 200 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 600 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 600 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 3100 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 49600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v9 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1674,0,1233,1233,0,1374]⟩
private theorem cell9 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 9*n ≤ 100*w 8) (_hi : 200*w 8 ≤ 19*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v9, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1674*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1233*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1233*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1374*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 300 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 300 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 300 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 300 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 100 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 300 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 300 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 1550 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 24800 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v10 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1767,0,1140,1140,0,1467]⟩
private theorem cell10 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 19*n ≤ 200*w 8) (_hi : 10*w 8 ≤ 1*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v10, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1767*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1140*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 10 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 10 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 10 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 10 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 10 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 10 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 10 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 10 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 930 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1140*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 10 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 10 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 10 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 10 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 10 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 10 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 10 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 10 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 930 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1467*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 400 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 600 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 600 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 600 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 600 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 200 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 600 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 600 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 3100 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 49600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v11 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1860,0,1047,1047,0,1560]⟩
private theorem cell11 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 1*n ≤ 10*w 8) (_hi : 200*w 8 ≤ 21*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v11, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1860*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1047*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 1047*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 200 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 18600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1560*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 10 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 20 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 30 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 30 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 10 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 30 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 30 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 10 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 10 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 30 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 30 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 155 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 2480 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v12 : Half := ⟨18600, [0,0,0,1050,1100,900,736,0,1953,0,954,954,0,1653]⟩
private theorem cell12 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 21*n ≤ 200*w 8) (_hi : 100*w 8 ≤ 11*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v12, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1050*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 736*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 91 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1953*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 954*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 9300 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 954*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (_hi) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 9300 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1653*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 400 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 600 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 600 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 600 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 600 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 200 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 600 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 600 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 3100 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 49600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v13 : Half := ⟨9300, [0,0,0,525,550,450,329,0,1023,0,450,450,0,873]⟩
private theorem cell13 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 11*n ≤ 100*w 8) (_hi : 200*w 8 ≤ 23*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v13, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 9300*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 9300*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 9300*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 525*n ≤ 9300*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 2 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 372 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 550*n ≤ 9300*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 4 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (t9)))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 h _lo _hi hn0
    omega
  · change 450*n ≤ 9300*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 329*n ≤ 9300*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 300 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 300 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 300 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 1550 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 15500 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 221 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 0*n ≤ 9300*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1023*n ≤ 9300*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 9300*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 450*n ≤ 9300*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 1 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 1 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 1 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 1 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 1 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 1 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 1 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 1 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 1 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 1 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 1 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 124 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega
  · change 450*n ≤ 9300*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 1 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 1 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 1 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 1 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 1 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 1 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 1 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 1 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 1 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 1 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h15) (show (0:Int) ≤ 1 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 124 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega
  · change 0*n ≤ 9300*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 873*n ≤ 9300*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 300 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 300 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 300 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 300 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 100 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 300 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 300 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 1550 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 24800 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v14 : Half := ⟨18600, [0,0,0,1089,1100,900,355,0,2139,0,939,939,0,1839]⟩
private theorem cell14 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 23*n ≤ 200*w 8) (_hi : 25*w 8 ≤ 3*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v14, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0*n ≤ 18600*w 0
    have e := h.nonneg 0 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 1
    have e := h.nonneg 1 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 2
    have e := h.nonneg 2 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1089*n ≤ 18600*w 3
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 200 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 1550 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 12400 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 1100*n ≤ 18600*w 4
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 2 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 2 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 6 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 2 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 2 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 310 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 900*n ≤ 18600*w 5
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 4 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 6 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 4 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 2 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 6 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 6 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 2 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 6 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 6 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 31 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 434 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (t10))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 h _lo _hi hn0
    omega
  · change 355*n ≤ 18600*w 6
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 40 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 40 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 120 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 40 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 120 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 40 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 40 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 120 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h16) (show (0:Int) ≤ 40 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 620 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 6200 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 149 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 2139*n ≤ 18600*w 8
    have t0 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 1 by decide)
    have joint := t0
    clear t0 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 9
    have e := h.nonneg 9 (by decide)
    clear h _lo _hi hn0
    omega
  · change 939*n ≤ 18600*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 6200 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (t4))))
    clear t0 t1 t2 t3 t4 h _lo _hi hn0
    omega
  · change 939*n ≤ 18600*w 11
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 200 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 6200 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (t4))))
    clear t0 t1 t2 t3 t4 h _lo _hi hn0
    omega
  · change 0*n ≤ 18600*w 12
    have e := h.nonneg 12 (by decide)
    clear h _lo _hi hn0
    omega
  · change 1839*n ≤ 18600*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 200 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 400 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 600 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 600 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 200 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 600 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 600 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 200 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 200 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 600 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 600 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 3100 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 49600 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega

private def v15 : Half := ⟨3100, [194,197,194,0,0,0,0,0,0,172,172,0,322,299]⟩
private theorem cell15 (w : W) (n : Int) (h : Bounds w n)
    (_lo : 3*n ≤ 25*w 8) (_hi : 1*w 8 ≤ 1*n) : HasHalf w n := by
  have hn0 := h.n_nonneg
  refine ⟨v15, by decide +kernel, ?_⟩
  unfold Half.fits
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 194*n ≤ 3100*w 0
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 50 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 100 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 50 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 50 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 50 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 124 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega
  · change 197*n ≤ 3100*w 1
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 50 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 50 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 50 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 100 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 124 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 6200 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (t11)))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 h _lo _hi hn0
    omega
  · change 194*n ≤ 3100*w 2
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 100 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 50 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 50 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 100 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 100 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 100 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 50 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 124 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 7750 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega
  · change 0*n ≤ 3100*w 3
    have e := h.nonneg 3 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 3100*w 4
    have e := h.nonneg 4 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 3100*w 5
    have e := h.nonneg 5 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 3100*w 6
    have e := h.nonneg 6 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 3100*w 7
    have e := h.nonneg 7 (by decide)
    clear h _lo _hi hn0
    omega
  · change 0*n ≤ 3100*w 8
    have e := h.nonneg 8 (by decide)
    clear h _lo _hi hn0
    omega
  · change 172*n ≤ 3100*w 9
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 25 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 25 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 25 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 775 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (t4))))
    clear t0 t1 t2 t3 t4 h _lo _hi hn0
    omega
  · change 172*n ≤ 3100*w 10
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 25 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h5) (show (0:Int) ≤ 25 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 25 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 31 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 775 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (t4))))
    clear t0 t1 t2 t3 t4 h _lo _hi hn0
    omega
  · change 0*n ≤ 3100*w 11
    have e := h.nonneg 11 (by decide)
    clear h _lo _hi hn0
    omega
  · change 322*n ≤ 3100*w 12
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 50 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 100 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 150 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 150 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 50 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 150 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 150 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 50 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h12) (show (0:Int) ≤ 50 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 150 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 150 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 775 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 62 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 12400 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (t13)))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 h _lo _hi hn0
    omega
  · change 299*n ≤ 3100*w 13
    have t0 := Int.mul_le_mul_of_nonneg_left (h.h0) (show (0:Int) ≤ 100 by decide)
    have t1 := Int.mul_le_mul_of_nonneg_left (h.h1) (show (0:Int) ≤ 200 by decide)
    have t2 := Int.mul_le_mul_of_nonneg_left (h.h2) (show (0:Int) ≤ 300 by decide)
    have t3 := Int.mul_le_mul_of_nonneg_left (h.h3) (show (0:Int) ≤ 300 by decide)
    have t4 := Int.mul_le_mul_of_nonneg_left (h.h6) (show (0:Int) ≤ 100 by decide)
    have t5 := Int.mul_le_mul_of_nonneg_left (h.h7) (show (0:Int) ≤ 300 by decide)
    have t6 := Int.mul_le_mul_of_nonneg_left (h.h8) (show (0:Int) ≤ 300 by decide)
    have t7 := Int.mul_le_mul_of_nonneg_left (h.h9) (show (0:Int) ≤ 100 by decide)
    have t8 := Int.mul_le_mul_of_nonneg_left (h.h11) (show (0:Int) ≤ 100 by decide)
    have t9 := Int.mul_le_mul_of_nonneg_left (h.h13) (show (0:Int) ≤ 300 by decide)
    have t10 := Int.mul_le_mul_of_nonneg_left (h.h14) (show (0:Int) ≤ 300 by decide)
    have t11 := Int.mul_le_mul_of_nonneg_left (h.core) (show (0:Int) ≤ 1550 by decide)
    have t12 := Int.mul_le_mul_of_nonneg_left (_lo) (show (0:Int) ≤ 124 by decide)
    have t13 := Int.mul_le_mul_of_nonneg_left (Int.le_of_eq h.total.symm) (show (0:Int) ≤ 24800 by decide)
    have t14 := Int.mul_le_mul_of_nonneg_left (hn0) (show (0:Int) ≤ 23 by decide)
    have joint := Int.add_le_add t0 (Int.add_le_add t1 (Int.add_le_add t2 (Int.add_le_add t3 (Int.add_le_add t4 (Int.add_le_add t5 (Int.add_le_add t6 (Int.add_le_add t7 (Int.add_le_add t8 (Int.add_le_add t9 (Int.add_le_add t10 (Int.add_le_add t11 (Int.add_le_add t12 (Int.add_le_add t13 (t14))))))))))))))
    clear t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 h _lo _hi hn0
    omega

theorem sparse_half (w : W) (n : Int) (pos : 0 < n)
    (hn : ∀ i, i < 14 → 0 ≤ w i)
    (mass : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 11 + w 12 + w 13 = n)
    (core : n ≤ 2 * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7))
    (indep : ∀ mask, independent mask = true → 31 * weighted mask w ≤ 11 * n) : HasHalf w n := by
  have h : Bounds w n := by
    refine ⟨hn, by omega, mass, core, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have g := indep 1336 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 2360 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 2416 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 2528 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 2752 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 4544 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 4615 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 4739 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 4801 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 5127 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 5376 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 8711 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 9223 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 9230 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 9244 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 9272 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 10296 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
    · have g := indep 10752 (by decide +kernel)
      simp (config := { decide := true }) [weighted] at g
      omega
  have low0 : 0*n ≤ 1*w 8 := by have := hn 8 (by decide); omega
  have ceiling : 1*w 8 ≤ 1*n := by
    have := hn 0 (by decide)
    have := hn 1 (by decide)
    have := hn 2 (by decide)
    have := hn 3 (by decide)
    have := hn 4 (by decide)
    have := hn 5 (by decide)
    have := hn 6 (by decide)
    have := hn 7 (by decide)
    have := hn 9 (by decide)
    have := hn 10 (by decide)
    have := hn 11 (by decide)
    have := hn 12 (by decide)
    have := hn 13 (by decide)
    omega
  by_cases upper0 : 20*w 8 ≤ 1*n
  · exact cell0 w n h low0 upper0
  have low1 : 1*n ≤ 20*w 8 := by omega
  by_cases upper1 : 200*w 8 ≤ 11*n
  · exact cell1 w n h low1 upper1
  have low2 : 11*n ≤ 200*w 8 := by omega
  by_cases upper2 : 50*w 8 ≤ 3*n
  · exact cell2 w n h low2 upper2
  have low3 : 3*n ≤ 50*w 8 := by omega
  by_cases upper3 : 200*w 8 ≤ 13*n
  · exact cell3 w n h low3 upper3
  have low4 : 13*n ≤ 200*w 8 := by omega
  by_cases upper4 : 100*w 8 ≤ 7*n
  · exact cell4 w n h low4 upper4
  have low5 : 7*n ≤ 100*w 8 := by omega
  by_cases upper5 : 40*w 8 ≤ 3*n
  · exact cell5 w n h low5 upper5
  have low6 : 3*n ≤ 40*w 8 := by omega
  by_cases upper6 : 25*w 8 ≤ 2*n
  · exact cell6 w n h low6 upper6
  have low7 : 2*n ≤ 25*w 8 := by omega
  by_cases upper7 : 200*w 8 ≤ 17*n
  · exact cell7 w n h low7 upper7
  have low8 : 17*n ≤ 200*w 8 := by omega
  by_cases upper8 : 100*w 8 ≤ 9*n
  · exact cell8 w n h low8 upper8
  have low9 : 9*n ≤ 100*w 8 := by omega
  by_cases upper9 : 200*w 8 ≤ 19*n
  · exact cell9 w n h low9 upper9
  have low10 : 19*n ≤ 200*w 8 := by omega
  by_cases upper10 : 10*w 8 ≤ 1*n
  · exact cell10 w n h low10 upper10
  have low11 : 1*n ≤ 10*w 8 := by omega
  by_cases upper11 : 200*w 8 ≤ 21*n
  · exact cell11 w n h low11 upper11
  have low12 : 21*n ≤ 200*w 8 := by omega
  by_cases upper12 : 100*w 8 ≤ 11*n
  · exact cell12 w n h low12 upper12
  have low13 : 11*n ≤ 100*w 8 := by omega
  by_cases upper13 : 200*w 8 ≤ 23*n
  · exact cell13 w n h low13 upper13
  have low14 : 23*n ≤ 200*w 8 := by omega
  by_cases upper14 : 25*w 8 ≤ 3*n
  · exact cell14 w n h low14 upper14
  have low15 : 3*n ≤ 25*w 8 := by omega
  exact cell15 w n h low15 ceiling

#print axioms sparse_half
end VegaBandIntegral

