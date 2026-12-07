import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

namespace Erdos132.SignedBankCounting

open Finset
open scoped Classical Pointwise

/-- Each site label occurs at either end of precisely h−1 ordered pairs
of distinct site labels. The finite weights may be arbitrary. -/
theorem offDiag_weights {ι : Type*} (S : Finset ι) (w : ι → ℕ) :
    (∑ p ∈ S.offDiag, (w p.1 + w p.2)) =
      2*((S.card-1)*(∑ i ∈ S, w i)) := by
  classical
  have grid : S.offDiag = (S ×ˢ S).filter (fun p => p.1 ≠ p.2) := by
    ext ⟨x,y⟩
    simp only [mem_offDiag,mem_filter,mem_product, and_assoc]
  have row (i : ι) (hi : i ∈ S) (k : ℕ) :
      (∑ j ∈ S, if i ≠ j then k else 0) = (S.card-1)*k := by
    have er : S.filter (fun j => i ≠ j) = S.erase i := by
      ext j
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨Ne.symm h.2,h.1⟩, fun h => ⟨h.2,Ne.symm h.1⟩⟩
    rw [← sum_filter, er]
    simp [card_erase_of_mem hi]
  have first : (∑ p ∈ S.offDiag, w p.1) = (S.card-1)*(∑ i ∈ S,w i) := by
    rw [grid, sum_filter, sum_product, mul_sum]
    exact sum_congr rfl fun i hi => row i hi (w i)
  have second : (∑ p ∈ S.offDiag, w p.2) = (S.card-1)*(∑ i ∈ S,w i) := by
    rw [grid, sum_filter, sum_product_right, mul_sum]
    apply sum_congr rfl
    intro i hi
    simpa only [ne_comm] using row i hi (w i)
  rw [sum_add_distrib, first, second, two_mul]

/-- Count a set of directed edges first by signed difference and then by
its ordered pair of distinct endpoint labels. -/
theorem double_count {ε G : Type*} [AddCommGroup G]
    (E : Finset ε) (S : Finset G) (w : G → ℕ) (n : ℕ)
    (src dst : ε → G) (labels : ∀ e ∈ E, (src e,dst e) ∈ S.offDiag)
    (weight : (∑ i ∈ S, w i) = n)
    (lower : ∀ g ∈ (S-S).erase 0, n+1 ≤ (E.filter (fun e => src e-dst e=g)).card)
    (upper : ∀ p ∈ S.offDiag,
      (E.filter (fun e => (src e,dst e)=p)).card ≤ w p.1 + w p.2) :
    ((S-S).erase 0).card*(n+1) ≤ 2*((S.card-1)*n) := by
  classical
  have diff (e : ε) (he : e ∈ E) : src e-dst e ∈ (S-S).erase 0 := by
    obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp (labels e he)
    exact mem_erase.mpr ⟨sub_ne_zero.mpr ne, mem_sub.mpr ⟨_,hs,_,ht,rfl⟩⟩
  calc
    _ = ∑ _ ∈ (S-S).erase 0, n+1 := by simp
    _ ≤ ∑ g ∈ (S-S).erase 0, (E.filter (fun e => src e-dst e=g)).card :=
      sum_le_sum lower
    _ = E.card := (card_eq_sum_card_fiberwise diff).symm
    _ = ∑ p ∈ S.offDiag, (E.filter (fun e => (src e,dst e)=p)).card :=
      card_eq_sum_card_fiberwise labels
    _ ≤ ∑ p ∈ S.offDiag, w p.1+w p.2 := sum_le_sum upper
    _ = _ := by rw [offDiag_weights, weight]

theorem strict_cap {G : Type*} [AddCommGroup G] (S : Finset G) (n : ℕ)
    (many : 2 ≤ S.card)
    (h : ((S-S).erase 0).card*(n+1) ≤ 2*((S.card-1)*n)) :
    (S-S).card+2 ≤ 2*S.card := by
  classical
  obtain ⟨s,hs⟩ := card_pos.mp (by omega : 0 < S.card)
  have hz : (0 : G) ∈ S-S := mem_sub.mpr ⟨_,hs,_,hs,sub_self _⟩
  have er := card_erase_add_one hz
  by_contra bad
  have low : 2*(S.card-1) ≤ ((S-S).erase 0).card := by omega
  have cmp := (Nat.mul_le_mul_right (n+1) low).trans h
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at cmp
  omega

#print axioms offDiag_weights
#print axioms double_count
#print axioms strict_cap
end Erdos132.SignedBankCounting
