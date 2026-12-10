import Mathlib

namespace Erdos552

theorem odd_rank_two_hollow_product (x y e : ℤ)
    (h : 0*e = x*y+y*x) : x=0 ∨ y=0 := by
  have he : x*y=0 := by nlinarith only [h]
  exact mul_eq_zero.mp he

theorem odd_rank_two_unit_positive (p q : ℤ)
    (hp : 0 < p) (hq : 0 < q) (h : p*q=1) :
    p=1 ∧ q=1 := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hp2 := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ p by omega)
  have hq2 := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ q by omega)
  constructor <;> nlinarith only [h,hp1,hq1,hp2,hq2]

theorem odd_rank_two_star_three {α : Type*} [DecidableEq α]
    (b u v w : α) (S : Finset α)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hs : S.card = 2)
    (h₁ : b ∈ S ∨ u ∈ S) (h₂ : b ∈ S ∨ v ∈ S)
    (h₃ : b ∈ S ∨ w ∈ S) : b ∈ S := by
  by_contra hn
  have hu : u ∈ S := h₁.resolve_left hn
  have hv : v ∈ S := h₂.resolve_left hn
  have hw : w ∈ S := h₃.resolve_left hn
  have hsub : ({u,v,w} : Finset α) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · simpa [h] using hu
    · simpa [h] using hv
    · simpa [h] using hw
  have hc := Finset.card_le_card hsub
  simp [huv,huw,hvw,hs] at hc

theorem odd_rank_two_disjoint_cross {α : Type*} [DecidableEq α]
    (a b c d : α) (S : Finset α)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hs : S.card = 2)
    (h₁ : a ∈ S ∨ b ∈ S) (h₂ : c ∈ S ∨ d ∈ S) :
    S = {a,c} ∨ S = {a,d} ∨ S = {b,c} ∨ S = {b,d} := by
  have aux (x y : α) (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
      S = {x,y} := by
    have hsub : ({x,y} : Finset α) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · simpa [h] using hx
      · simpa [h] using hy
    have hcard : S.card ≤ ({x,y} : Finset α).card := by simp [hs,hxy]
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  rcases h₁ with ha | hb <;> rcases h₂ with hc | hd
  · exact Or.inl (aux a c hac ha hc)
  · exact Or.inr (Or.inl (aux a d had ha hd))
  · exact Or.inr (Or.inr (Or.inl (aux b c hbc hb hc)))
  · exact Or.inr (Or.inr (Or.inr (aux b d hbd hb hd)))

theorem odd_rank_two_capacity (a x y : ℤ)
    (hx : a ≤ x) (hy : a ≤ y) (hc : x+y ≤ 2*a-1) : False := by omega

end Erdos552

#print axioms Erdos552.odd_rank_two_hollow_product
#print axioms Erdos552.odd_rank_two_unit_positive
#print axioms Erdos552.odd_rank_two_star_three
#print axioms Erdos552.odd_rank_two_disjoint_cross
#print axioms Erdos552.odd_rank_two_capacity
