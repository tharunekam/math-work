import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod

namespace Erdos132.DegreeFourCharge

open Finset

/-- Two distinct degree-two neighbors per degree-four vertex pay for the
excess above average degree three. The relation need only be symmetric on
the finite site set; loops and vertices of degrees zero or one are allowed. -/
theorem ordered_bound {α : Type*} [DecidableEq α] (S : Finset α) (R : α → α → Prop)
    [DecidableRel R]
    (symm : ∀ x ∈ S, ∀ y ∈ S, R x y → R y x)
    (maximum : ∀ x ∈ S, (S.filter (R x)).card ≤ 4)
    (four : ∀ x ∈ S, (S.filter (R x)).card=4 →
      ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ R x y ∧ R x z ∧
        (S.filter (R y)).card=2 ∧ (S.filter (R z)).card=2) :
    (S.offDiag.filter (fun e => R e.1 e.2)).card ≤ 3*S.card := by
  classical
  let deg (x : α) := (S.filter (R x)).card
  let H := S.filter fun x => deg x=4
  let L := S.filter fun x => deg x=2
  have lower (x : α) (hx : x ∈ H) : 2 ≤ (L.filter (R x)).card := by
    obtain ⟨xs,xd⟩ := mem_filter.mp hx
    obtain ⟨y,hy,z,hz,yz,xy,xz,dy,dz⟩ := four x xs xd
    exact one_lt_card.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨hy,dy⟩,xy⟩,
      z,mem_filter.mpr ⟨mem_filter.mpr ⟨hz,dz⟩,xz⟩,yz⟩
  have upper (y : α) (hy : y ∈ L) : (H.filter (fun x => R x y)).card ≤ 2 := by
    obtain ⟨ys,yd⟩ := mem_filter.mp hy
    change deg y=2 at yd
    rw [←yd]
    apply card_le_card
    intro x hx
    obtain ⟨hh,xy⟩ := mem_filter.mp hx
    have xs := (mem_filter.mp hh).1
    exact mem_filter.mpr ⟨xs,symm x xs y ys xy⟩
  have count : 2*H.card ≤ 2*L.card := calc
    _ = ∑ _ ∈ H, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ H, (L.filter (R x)).card := sum_le_sum lower
    _ = ∑ y ∈ L, (H.filter (fun x => R x y)).card := by
      simp only [card_filter]
      exact sum_comm
    _ ≤ ∑ _ ∈ L, (2 : ℕ) := sum_le_sum upper
    _ = _ := by simp [Nat.mul_comm]
  have balance : H.card ≤ L.card := by omega
  have point (x : α) (hx : x ∈ S) :
      deg x+(if deg x=2 then 1 else 0) ≤ 3+(if deg x=4 then 1 else 0) := by
    have maxd : deg x ≤ 4 := maximum x hx
    split_ifs <;> omega
  have tally := sum_le_sum point
  have low : (∑ x ∈ S, (if deg x=2 then 1 else 0 : ℕ))=L.card := (card_filter _ _).symm
  have high : (∑ x ∈ S, (if deg x=4 then 1 else 0 : ℕ))=H.card := (card_filter _ _).symm
  have three : (∑ _ ∈ S, (3 : ℕ))=3*S.card := by simp [Nat.mul_comm]
  rw [sum_add_distrib,sum_add_distrib,low,high,three] at tally
  have sum_bound : (∑ x ∈ S, deg x) ≤ 3*S.card := by omega
  let E := S.offDiag.filter (fun e => R e.1 e.2)
  calc
    E.card = ∑ x ∈ S, (E.filter (fun e => e.1=x)).card :=
      card_eq_sum_card_fiberwise (f:=Prod.fst) (fun e he => (mem_offDiag.mp (mem_filter.mp he).1).1)
    _ ≤ ∑ x ∈ S, deg x := by
      apply sum_le_sum
      intro x _
      apply card_le_card_of_injOn Prod.snd
      · intro e he
        obtain ⟨edge,first⟩ := mem_filter.mp he
        obtain ⟨base,rel⟩ := mem_filter.mp edge
        exact mem_filter.mpr ⟨(mem_offDiag.mp base).2.1,first ▸ rel⟩
      · intro e he f hf eq
        exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq
    _ ≤ _ := sum_bound

end Erdos132.DegreeFourCharge

#print axioms Erdos132.DegreeFourCharge.ordered_bound
