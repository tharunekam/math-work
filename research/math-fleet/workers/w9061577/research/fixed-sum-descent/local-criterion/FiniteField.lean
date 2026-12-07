import Mathlib

open Finset

namespace W9061577.LocalFieldValues

section Counting

variable {K : Type*} [Fintype K] [DecidableEq K]

private def values (f : K → K) := univ.image f
private def fiber (f : K → K) (b : K) := univ.filter fun x => f x=b
private def pairs (f : K → K) := (univ : Finset (K×K)).filter fun z => f z.1=f z.2

private theorem count_inequality (f : K → K) :
    4*Fintype.card K ≤ (pairs f).card+4*(values f).card := by
  have hmass : Fintype.card K = ∑ b ∈ values f, (fiber f b).card := by
    simpa [values,fiber] using card_eq_sum_card_image f univ
  have hrect (b : K) :
      (pairs f).filter (fun z => f z.1=b) = (fiber f b) ×ˢ (fiber f b) := by
    ext ⟨x,y⟩
    simp only [pairs, fiber, mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h,h'⟩; exact ⟨h',h.symm.trans h'⟩
    · rintro ⟨h,h'⟩; exact ⟨h.trans h'.symm,h⟩
  have hcoll : (pairs f).card = ∑ b ∈ values f, (fiber f b).card*(fiber f b).card := by
    calc
      _ = ∑ b ∈ values f, ((pairs f).filter (fun z => f z.1=b)).card :=
        card_eq_sum_card_fiberwise (fun z _ => mem_image_of_mem _ (mem_univ z.1))
      _ = _ := by simp only [hrect,card_product]
  have hquad (n : ℕ) : 4*n ≤ n*n+4 := by
    exact_mod_cast (show (4:ℤ)*(n:ℤ) ≤ (n:ℤ)*(n:ℤ)+4 by
      nlinarith [sq_nonneg ((n:ℤ)-2)])
  calc
    _ = ∑ b ∈ values f, 4*(fiber f b).card := by rw [←mul_sum,←hmass]
    _ ≤ ∑ b ∈ values f, ((fiber f b).card*(fiber f b).card+4) :=
      sum_le_sum fun b _ => hquad _
    _ = _ := by rw [sum_add_distrib,←hcoll]; simp [mul_comm]

end Counting

section Field

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def conicParam : Option K → K×K
  | none => (1,-1)
  | some t => (1-(2+t)/(1+t+t^2),-t*((2+t)/(1+t+t^2)))

omit [Fintype K] in
private theorem conic_parametric (h3 : (3:K)≠0) (x y : K)
    (h : x^2+x*y+y^2=1) : ∃ t : Option K, conicParam t=(x,y) := by
  by_cases hx : x=1
  · subst x
    have hy : y*(y+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp hy with h0|h0
    · subst y
      exact ⟨some (-2),by simp [conicParam]⟩
    · have hminus : y=-1 := by linear_combination h0
      exact ⟨none,by simp [conicParam,hminus]⟩
  have hd : x-1≠0 := sub_ne_zero.mpr hx
  let t := y/(x-1)
  have ht : t*(x-1)=y := div_mul_cancel₀ _ hd
  have he : (1+t+t^2)*(x-1)+(2+t)=0 := by
    have he' : (x-1)*((1+t+t^2)*(x-1)+(2+t))=0 := by
      calc
        _ = x^2+x*y+y^2-1 := by rw [←ht]; ring
        _ = 0 := sub_eq_zero.mpr h
    exact (mul_eq_zero.mp he').resolve_left hd
  have hden : 1+t+t^2≠0 := by
    intro hz
    rw [hz,zero_mul,zero_add] at he
    have ht' : t=-2 := by linear_combination he
    rw [ht'] at hz
    apply h3
    linear_combination hz
  have hfrac : (2+t)/(1+t+t^2)=1-x := (div_eq_iff hden).mpr (by linear_combination he)
  refine ⟨some t,?_⟩
  simp only [conicParam,hfrac]
  apply Prod.ext
  · dsimp; ring
  · dsimp; linear_combination ht

private theorem cubic_count (h3 : (3:K)≠0) :
    Fintype.card K ≤ 2*(values (fun x : K => x^3-x)).card := by
  let f := fun x : K => x^3-x
  let d := (univ : Finset K).image fun x => (x,x)
  let q := (univ : Finset (Option K)).image conicParam
  have hsub : pairs f ⊆ d∪q := by
    rintro ⟨x,y⟩ h
    have hxy : x^3-x=y^3-y := (mem_filter.mp h).2
    by_cases he : x=y
    · subst y
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · have hzero : (x-y)*(x^2+x*y+y^2-1)=0 := by linear_combination hxy
      have hc := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr he)
      obtain ⟨t,ht⟩ := conic_parametric h3 x y (sub_eq_zero.mp hc)
      exact mem_union_right _ (mem_image.mpr ⟨t,mem_univ _,ht⟩)
  have hcap : (pairs f).card ≤ 2*Fintype.card K+1 := calc
    _ ≤ (d∪q).card := card_le_card hsub
    _ ≤ d.card+q.card := card_union_le ..
    _ ≤ (univ : Finset K).card+(univ : Finset (Option K)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp; omega
  have h := count_inequality f
  change Fintype.card K ≤ 2*(values f).card
  omega

private theorem square_count (c k : K) (hk : k≠0) :
    Fintype.card K < 2*(values (fun t : K => c-k*t^2)).card := by
  let f := fun t : K => c-k*t^2
  let d := (univ : Finset K).image fun x => (x,x)
  let q := ((univ : Finset K).erase 0).image fun x => (x,-x)
  have hsub : pairs f ⊆ d∪q := by
    rintro ⟨x,y⟩ h
    have hxy : c-k*x^2=c-k*y^2 := (mem_filter.mp h).2
    by_cases he : x=y
    · subst y
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · have hp : k*((x-y)*(x+y))=0 := by linear_combination -hxy
      have hs := (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hk)).resolve_left
        (sub_ne_zero.mpr he)
      have hy : y=-x := by linear_combination hs
      have hx : x≠0 := by intro hz; apply he; simp [hy,hz]
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨hx,mem_univ _⟩,by simp [hy]⟩)
  have hcap : (pairs f).card ≤ Fintype.card K+(Fintype.card K-1) := calc
    _ ≤ (d∪q).card := card_le_card hsub
    _ ≤ d.card+q.card := card_union_le ..
    _ ≤ (univ : Finset K).card+((univ : Finset K).erase 0).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp
  have h := count_inequality f
  have hpos : 0<Fintype.card K := Fintype.card_pos
  change Fintype.card K < 2*(values f).card
  omega

/-- A cubic value and an affine square value agree over any finite field of characteristic ≠3. -/
theorem cubic_square_exists (c k : K) (hk : k≠0) (h3 : (3:K)≠0) :
    ∃ z r : K, z^3-z=c-k*r^2 := by
  let f := fun x : K => x^3-x
  let g := fun x : K => c-k*x^2
  have hf : Fintype.card K ≤ 2*(values f).card := cubic_count h3
  have hg : Fintype.card K < 2*(values g).card := square_count c k hk
  by_contra h
  have hd : Disjoint (values f) (values g) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨z,_,hz⟩ := mem_image.mp hv
    obtain ⟨r,_,hr⟩ := mem_image.mp hw
    exact h ⟨z,r,hz.trans hr.symm⟩
  have hU := Finset.card_le_univ (values f ∪ values g)
  rw [card_union_of_disjoint hd] at hU
  omega

/-- The collision conic has at most q+1 affine points. -/
theorem conic_card_le (h3 : (3:K)≠0) :
    ((univ : Finset (K×K)).filter (fun t => t.1^2+t.1*t.2+t.2^2=1)).card ≤ Fintype.card K+1 := by
  calc
    _ ≤ ((univ : Finset (Option K)).image conicParam).card := by
      apply card_le_card
      intro t ht
      obtain ⟨u,hu⟩ := conic_parametric h3 t.1 t.2 (mem_filter.mp ht).2
      exact mem_image.mpr ⟨u,mem_univ _,hu⟩
    _ ≤ (univ : Finset (Option K)).card := card_image_le
    _ = _ := by simp

end Field
end W9061577.LocalFieldValues
