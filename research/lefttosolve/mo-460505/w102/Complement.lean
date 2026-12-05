import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

namespace MO460505.Projection

/-- On the twenty lines missing the root of an STS(13), A,B,C are the
three ten-element sets of lines hitting three particular radial directions.
The two complementary triples of directions support two lines in total. -/
theorem complementary_triples {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Finset ι) (n : Fintype.card ι = 20)
    (a : A.card = 10) (b : B.card = 10) (c : C.card = 10)
    (ab : (A ∩ B).card = 4) (ac : (A ∩ C).card = 4) (bc : (B ∩ C).card = 4) :
    ((Finset.univ \ (A ∪ B ∪ C)).card + (A ∩ B ∩ C).card) = 2 := by
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) C
  have h₃ := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h₄ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B ∪ C))
  have hu : (A ∩ C) ∪ (B ∩ C) = (A ∪ B) ∩ C := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have hi : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [hu, hi] at h₃
  rw [Finset.card_univ, n] at h₄
  omega

end MO460505.Projection
