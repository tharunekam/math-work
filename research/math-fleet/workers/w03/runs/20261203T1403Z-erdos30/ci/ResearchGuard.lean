import SidonTripleIncidence
import TensorSidon

example {A : Set ℕ} (hA : IsSidon A) {u v w : ℕ}
    (huv : 0 < u + v) (hvw : 0 < v + w) :
    (MathFleet.SidonTripleIncidence.Triple A u v ∧
      MathFleet.SidonTripleIncidence.Triple A (u + v) w) ↔
    (MathFleet.SidonTripleIncidence.Triple A u (v + w) ∧
      MathFleet.SidonTripleIncidence.Triple A v w) :=
  @MathFleet.SidonTripleIncidence.triple_associativity A hA u v w huv hvw

example {G K H : Type*} [AddCommMonoid G] [AddCommMonoid K]
    [AddCommGroup H] [Fintype H] (A : Finset G) (B : Finset K)
    {tag : G → K → H}
    (hS : IsSidon (TensorSidon.taggedSet ((A : Set G) ×ˢ (B : Set K)) tag))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    max A.card B.card ≤ Fintype.card H :=
  TensorSidon.finite_grid_max_card_le_tags A B hS hA hB

#print axioms MathFleet.SidonTripleIncidence.equal_start_of_equal_positive_difference
#print axioms MathFleet.SidonTripleIncidence.left_gluing
#print axioms MathFleet.SidonTripleIncidence.right_gluing
#print axioms MathFleet.SidonTripleIncidence.triple_associativity
#print axioms MathFleet.SidonTripleIncidence.triple_start_unique
#print axioms TensorSidon.tag_difference_injOn_common_columns
#print axioms TensorSidon.tag_difference_injOn_common_rows
#print axioms TensorSidon.common_columns_card_le
#print axioms TensorSidon.finite_grid_columns_le_tags
#print axioms TensorSidon.finite_grid_rows_le_tags
#print axioms TensorSidon.finite_grid_max_card_le_tags
#print axioms TensorSidon.full_grid_columns_le_tags
#print axioms TensorSidon.full_grid_rows_le_tags
#print axioms TensorSidon.full_grid_max_card_le_tags
#print axioms TensorSidon.rectangleFree_of_isSidon
#print axioms TensorSidon.isSidon_iff_rectangleFree
