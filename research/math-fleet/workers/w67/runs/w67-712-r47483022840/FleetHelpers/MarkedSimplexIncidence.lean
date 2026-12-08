import FleetHelpers.SimplexResidueHost
import Mathlib

namespace FleetHelpers.MarkedSimplexIncidence
open Finset FleetHelpers.OddSimplexFaces
variable {V : Type*} [Fintype V] [DecidableEq V]

def simplexMarks (F : Finset (Finset V)) (r : ℕ) : Finset (Finset V) :=
  (univ.powersetCard (r+1)).filter fun Q => 2≤r-(edgesOn F r Q).card

def degree (M : Finset (Finset V)) (S : Finset V) := (M.filter (S ⊆ ·)).card

/-- Double count a marked simplex together with an r-subset of a specified colour. -/
theorem incident (M A : Finset (Finset V)) :
    (∑ S∈A,degree M S)=(∑ Q∈M,(A.filter (· ⊆ Q)).card) := by
  classical
  simp only [degree,Finset.card_filter]
  rw [Finset.sum_comm]

theorem number_missing (F : Finset (Finset V)) (r : ℕ) (Q : Finset V) (hq : Q.card=r+1) :
    (((univ.powersetCard r) \ F).filter (· ⊆ Q)).card =
      r+1-(edgesOn F r Q).card := by
  classical
  have eq : ((univ.powersetCard r) \ F).filter (· ⊆ Q)=
      Q.powersetCard r \ edgesOn F r Q := by
    ext e
    simp only [edgesOn,mem_filter,mem_sdiff,mem_powersetCard,subset_univ,true_and]
    aesop
  have sub : edgesOn F r Q⊆Q.powersetCard r := filter_subset _ _
  rw [eq,card_sdiff_of_subset sub,card_powersetCard,hq,Nat.choose_succ_self_right]

theorem missing_total (F : Finset (Finset V)) (r : ℕ) :
    (∑ S∈(univ.powersetCard r) \ F,degree (simplexMarks F r) S)=
      ∑ Q∈simplexMarks F r,(r+1-(edgesOn F r Q).card) := by
  rw [incident]
  apply sum_congr rfl
  intro Q hQ
  exact number_missing F r Q (mem_powersetCard.mp (mem_filter.mp hQ).1).2

theorem present_total (F : Finset (Finset V)) (r : ℕ) (hu : ∀ S∈F,S.card=r) :
    (∑ S∈F,degree (simplexMarks F r) S)=∑ Q∈simplexMarks F r,(edgesOn F r Q).card := by
  rw [incident]
  apply sum_congr rfl
  intro Q _
  rw [FleetHelpers.OddSimplexAverage.inside_eq F r hu]
  rfl

/-- Distinct ordered marked extensions of an r-set are counted by a falling factorial of its
extension degree. Includes the exact correction for pairs with identical extensions. -/
theorem ordered_extensions (M : Finset (Finset V)) (S : Finset V) :
    ((M.filter (S ⊆ ·)).offDiag).card=degree M S*(degree M S-1) := by
  classical
  let I := M.filter (S ⊆ ·)
  change I.offDiag.card=I.card*(I.card-1)
  rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]

theorem conditional_square {α : Type*} (I : Finset α) (d : α → ℝ) :
    (∑ S∈I,d S)^2 ≤ (I.card:ℝ)*(∑ S∈I,(d S)^2) := by
  classical
  have z := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) d
  simpa using z

end FleetHelpers.MarkedSimplexIncidence
