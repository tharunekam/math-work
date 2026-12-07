import FiniteField

open Finset

namespace W9061577.DifferenceValues

section Cubic
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def f (x : K) := x^3-x
private def imf : Finset K := univ.image f
private def A (b : K) := univ.filter (fun x => f x=b)
private def Q : Finset (K×K) := univ.filter (fun t => t.1^2+t.1*t.2+t.2^2=1)
private def B (b : K) := (Q : Finset (K×K)).filter (fun t => f t.1=b)

omit [Fintype K] [DecidableEq K] in
private theorem collide (x y : K) (h : f x=f y) (hne : x≠y) : x^2+x*y+y^2=1 := by
  have h' : (x-y)*(x^2+x*y+y^2-1)=0 := by unfold f at h; linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hne))

private theorem pair_card (b : K) (htwo : (A b).card=2) : 3≤(B b).card := by
  obtain ⟨a,c,hac,he⟩ := Finset.card_eq_two.mp htwo
  have ha : a∈A b := by rw [he]; simp
  have hc : c∈A b := by rw [he]; simp
  have ha' : f a=b := (mem_filter.mp ha).2
  have hc' : f c=b := (mem_filter.mp hc).2
  have hq := collide a c (ha'.trans hc'.symm) hac
  have hf : f (-a-c)=f a := by unfold f; linear_combination (-2*a-c)*hq
  have hthird : -a-c ∈ A b := mem_filter.mpr ⟨mem_univ _,hf.trans ha'⟩
  rw [he] at hthird
  simp only [mem_insert,mem_singleton] at hthird
  obtain ⟨t,ht,hdiag⟩ : ∃ t : K, f t=b ∧ t^2+t*t+t^2=1 := by
    rcases hthird with h|h
    · have hx : c=-2*a := by linear_combination -h
      exact ⟨a,ha',by rw [hx] at hq; linear_combination hq⟩
    · have hx : a=-2*c := by linear_combination -h
      exact ⟨c,hc',by rw [hx] at hq; linear_combination hq⟩
  let T : Finset (K×K) := {(a,c),(c,a),(t,t)}
  have ht3 : T.card=3 := by
    have h₁ : (a,c)≠(c,a) := by grind
    have h₂ : (a,c)≠(t,t) := by grind
    have h₃ : (c,a)≠(t,t) := by grind
    simp [T,h₁,h₂,h₃]
  have hs : T ⊆ B b := by
    intro u hu
    simp only [T,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hq⟩,ha'⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by linear_combination hq⟩,hc'⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hdiag⟩,ht⟩
  simpa only [ht3] using card_le_card hs

private theorem fiber_bound (b : K) : 3*(A b).card ≤ (B b).card+3 := by
  by_cases ht : (A b).card=2
  · have := pair_card b ht
    omega
  let diag : Finset (K×K) := (A b).image (fun x => (x,x))
  have hsub : (A b) ×ˢ (A b) ⊆ B b ∪ diag := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    by_cases he : x=y
    · subst y
      exact mem_union_right _ (mem_image_of_mem _ hx)
    · have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,collide x y (hx'.trans hy'.symm) he⟩,hx'⟩)
  have hcap : (A b).card*(A b).card ≤ (B b).card+(A b).card := calc
    _ = ((A b) ×ˢ (A b)).card := by rw [card_product]
    _ ≤ (B b ∪ diag).card := card_le_card hsub
    _ ≤ (B b).card+diag.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add_left card_image_le _
  by_cases hh : 3≤(A b).card
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hh
    rw [hs] at hcap ⊢
    nlinarith
  · omega

/-- An elementary two-thirds lower bound for the value set of X³−X. -/
theorem strong_cubic_bound (h3 : (3:K)≠0) :
    2*Fintype.card K ≤ 3*((univ : Finset K).image f).card+1 := by
  have hm : Fintype.card K = ∑ b ∈ (imf : Finset K), (A b).card := by
    simpa [imf,A] using card_eq_sum_card_image (f : K→K) univ
  have hq : (Q : Finset (K×K)).card = ∑ b ∈ (imf : Finset K), (B b).card :=
    card_eq_sum_card_fiberwise (fun z _ => mem_image_of_mem _ (mem_univ z.1))
  have hsum : 3*Fintype.card K ≤ (Q : Finset (K×K)).card+3*(imf : Finset K).card := calc
    _ = ∑ b ∈ (imf : Finset K), 3*(A b).card := by rw [←mul_sum,←hm]
    _ ≤ ∑ b ∈ (imf : Finset K), ((B b).card+3) := sum_le_sum (fun b _ => fiber_bound b)
    _ = _ := by rw [sum_add_distrib,←hq]; simp [mul_comm]
  have hu : (Q : Finset (K×K)).card ≤ Fintype.card K+1 :=
    W9061577.LocalFieldValues.conic_card_le h3
  change 2*Fintype.card K ≤ 3*(imf : Finset K).card+1
  omega

end Cubic
end W9061577.DifferenceValues
