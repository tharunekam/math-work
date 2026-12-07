import StrongCubic

open Finset

namespace W9061577.DifferenceValues

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private def oddCubic (a b x : K) := a*x^3+b*x

omit [Fintype K] [DecidableEq K] in
private theorem three_distinct (a b x y z : K) (ha : a≠0) (hxy : x≠y)
    (hxz : x≠z) (hyz : y≠z) (hy : oddCubic a b x=oddCubic a b y)
    (hz : oddCubic a b x=oddCubic a b z) : x+y+z=0 := by
  have pair (u v : K) (huv : u≠v) (h : oddCubic a b u=oddCubic a b v) :
      a*(u^2+u*v+v^2)+b=0 := by
    have h' : (u-v)*(a*(u^2+u*v+v^2)+b)=0 := by unfold oddCubic at h; linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr huv)
  have hp : a*((y-z)*(x+y+z))=0 := by linear_combination pair x y hxy hy - pair x z hxz hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ha)).resolve_left (sub_ne_zero.mpr hyz)

private theorem weak_cubic_bound (a b : K) (ha : a≠0) :
    Fintype.card K ≤ 3*((univ : Finset K).image (oddCubic a b)).card := by
  let g:=oddCubic a b
  have hc (v:K) : (univ.filter (fun x => g x=v)).card ≤ 3 := by
    by_contra! h
    obtain ⟨x,y,z,w,hx,hy,hz,hw,hxy,hxz,hxw,hyz,hyw,hzw⟩ := three_lt_card_iff.mp h
    have Hx := (mem_filter.mp hx).2
    have Hy := (mem_filter.mp hy).2
    have Hz := (mem_filter.mp hz).2
    have Hw := (mem_filter.mp hw).2
    have h1 := three_distinct a b x y z ha hxy hxz hyz (Hx.trans Hy.symm) (Hx.trans Hz.symm)
    have h2 := three_distinct a b x y w ha hxy hxw hyw (Hx.trans Hy.symm) (Hx.trans Hw.symm)
    exact hzw (by linear_combination h1-h2)
  calc
    _ = ∑ v ∈ univ.image g, (univ.filter (fun x => g x=v)).card := by
      simpa only [card_univ] using card_eq_sum_card_image g univ
    _ ≤ ∑ _v ∈ univ.image g, 3 := sum_le_sum (fun v _ => hc v)
    _ = _ := by simp [g,mul_comm]

private theorem odd_value_count (g : K→K) (h0 : g 0=0) (hg : ∀ x, g (-x) = -g x)
    (h2 : (2:K)≠0) : Odd ((univ : Finset K).image g).card := by
  classical
  let S:=univ.image g
  let key:=Fintype.equivFin K
  let P:=S.filter (fun x => key x<key (-x))
  let N:=P.image (fun x => -x)
  have zero : 0∈S := mem_image.mpr ⟨0,mem_univ _,h0⟩
  have symm (x : K) (hx : x∈S) : -x∈S := by
    obtain ⟨t,_,ht⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨-t,mem_univ _,by rw [hg,ht]⟩
  have hsum : S=insert 0 (P∪N) := by
    ext x
    constructor
    · intro hx
      rcases lt_trichotomy (key x) (key (-x)) with he|he|he
      · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx,he⟩))
      · have hh : x=-x := key.injective he
        have htw : (2:K)*x=0 := by linear_combination hh
        exact mem_insert.mpr (Or.inl ((mul_eq_zero.mp htw).resolve_left h2))
      · apply mem_insert_of_mem
        apply mem_union_right
        exact mem_image.mpr ⟨-x,mem_filter.mpr ⟨symm x hx,by simpa using he⟩,neg_neg x⟩
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · exact zero
      rcases mem_union.mp hx with hp|hn
      · exact (mem_filter.mp hp).1
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
        exact symm _ (mem_filter.mp hy).1
  have hdis : Disjoint P N := by
    apply disjoint_left.mpr
    intro x hx hn
    obtain ⟨y,hy,hxy⟩ := mem_image.mp hn
    have hlt := (mem_filter.mp hx).2
    have hlt' := (mem_filter.mp hy).2
    rw [←hxy,neg_neg] at hlt
    exact (not_lt_of_ge hlt.le) hlt'
  have hzero : 0∉P∪N := by
    intro h
    rcases mem_union.mp h with h|h
    · simpa using (mem_filter.mp h).2
    · obtain ⟨y,hy,he⟩ := mem_image.mp h
      have hy0 : y=0 := neg_eq_zero.mp he
      simpa [hy0] using (mem_filter.mp hy).2
  have hN : N.card=P.card := card_image_of_injective P neg_injective
  change Odd S.card
  rw [hsum,card_insert_of_notMem hzero,card_union_of_disjoint hdis,hN]
  exact ⟨P.card,by omega⟩

/-- X³−X added to an arbitrary nonzero-leading odd cubic represents every field element. -/
theorem cubic_plus_cubic (c a b : K) (ha : a≠0) (h2 : (2:K)≠0) (h3 : (3:K)≠0) :
    ∃ z y : K, f z + (a*y^3+b*y)=c := by
  let g:=oddCubic a b
  let S:=(univ : Finset K).image f
  let T:=(univ : Finset K).image g
  let U:=(univ : Finset K).image (fun y => c-g y)
  have hs : 2*Fintype.card K ≤ 3*S.card+1 := strong_cubic_bound h3
  have ht : Fintype.card K ≤ 3*T.card := weak_cubic_bound a b ha
  obtain ⟨s,hs'⟩ : Odd S.card := odd_value_count f (by simp [f]) (fun x => by unfold f; ring) h2
  obtain ⟨t,ht'⟩ : Odd T.card := odd_value_count g (by simp [g,oddCubic])
    (fun x => by dsimp [g,oddCubic]; ring) h2
  have ho : Odd (Fintype.card K) := by
    simpa using odd_value_count (fun x : K => x) rfl (fun x => rfl) h2
  obtain ⟨q,hq⟩ := ho
  have hu : U.card=T.card := by
    have HH : U=T.image (fun x => c-x) := by simp only [U,T,Finset.image_image,Function.comp_def]
    rw [HH]
    exact card_image_of_injective _ (fun x y h => by linear_combination -h)
  by_contra h
  have hd : Disjoint S U := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨z,_,hz⟩ := mem_image.mp hv
    obtain ⟨y,_,hy⟩ := mem_image.mp hw
    apply h
    exact ⟨z,y,by change f z+g y=c; linear_combination hz-hy⟩
  have hm:=card_le_univ (S∪U)
  rw [card_union_of_disjoint hd,hu] at hm
  omega

end W9061577.DifferenceValues
