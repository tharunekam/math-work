import QuadCoverage
import QuadMetric

namespace Erdos132.QuadraticPalette
open Finset Erdos132.PlanarGram

def HasPalette (A : Finset Plane) : Prop :=
  ∀ x∈A, ∀ y∈A, x≠y → ∃ d∈palette, scaled x y=ev d

/-- The search counts each physical ordered pair by its two profile labels. -/
theorem from_profiles (A : Finset Plane) (f : Frame) (nonzero : f.den≠0)
    (grade : f.check=true) (code : Plane→Profile)
    (represented : ∀ x∈A, code x∈f.pool)
    (pair : ∀ x∈A, ∀ y∈A, ev (f.pair (code x) (code y))=ev f.den*scaled x y)
    (values : HasPalette A) :
    (A.offDiag.filter (fun e => scaled e.1 e.2=ev f.d)).card≤2*A.card := by
  classical
  have dn : ev f.den≠0 := fun h => nonzero (ev_inj (h.trans ev.map_zero.symm))
  have inj : Set.InjOn code (A : Set Plane) := by
    intro x hx y hy eq
    have h := pair x hx y hy
    rw [eq] at h
    have zer : f.pair (code y) (code y)=0 := by
      simp [Frame.pair,Frame.form]
    rw [zer,map_zero] at h
    by_contra ne
    have pos : 0<scaled x y := mul_pos (by norm_num) (sqDist_pos ne)
    exact (mul_ne_zero dn pos.ne') h.symm
  let C := A.image code
  have subset : ∀p∈C, p∈f.pool := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact represented x hx
  have cl : ∀p∈C, ∀q∈C, p≠q → f.adj p q=true := by
    intro p hp q hq pq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    obtain ⟨d,hd,eq⟩ := values x hx y hy (fun h => pq (congrArg code h))
    refine List.any_eq_true.mpr ⟨d,hd,decide_eq_true (ev_inj ?_)⟩
    rw [map_mul,←eq]
    exact pair x hx y hy
  have bound := checked_subset f nonzero grade C subset cl
  have hcard : C.card=A.card := card_image_of_injOn inj
  rw [←hcard]
  refine le_trans ?_ bound
  apply card_le_card_of_injOn (fun e : Plane×Plane => (code e.1,code e.2))
  · rintro ⟨x,y⟩ hx
    obtain ⟨hxy,eq⟩ := mem_filter.mp hx
    obtain ⟨ha,hb,ab⟩ := mem_offDiag.mp hxy
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb,
      fun h => ab (inj ha hb h)⟩,decide_eq_true (ev_inj ?_)⟩
    rw [map_mul,←eq]
    exact pair x ha y hb
  · rintro ⟨x,y⟩ h₁ ⟨u,v⟩ h₂ eq
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp h₁).1
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp (mem_filter.mp h₂).1
    exact Prod.ext (inj hx hu (congrArg Prod.fst eq)) (inj hy hv (congrArg Prod.snd eq))

theorem anchored (A : Finset Plane) (values : HasPalette A) (a b c : Plane)
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (f : Frame)
    (hd : ev f.d=scaled a b) (he : ev f.e=scaled a c) (hm : ev f.m=scaled b c)
    (line : f.line=true → c=a ∧ ∀x∈A, gram a b x=0)
    (nonzero : f.den≠0) (grade : f.check=true) :
    (A.offDiag.filter (fun e => scaled e.1 e.2=ev f.d)).card≤2*A.card := by
  classical
  have known (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) :
      ∃t∈withZero, ev t=scaled x y := by
    by_cases eq : x=y
    · subst y
      exact ⟨0,List.mem_cons_self,by simp⟩
    · obtain ⟨t,ht,eqt⟩ := values x hx y hy eq
      exact ⟨t,List.mem_cons_of_mem _ ht,eqt.symm⟩
  let tag (x y : Plane) : K := if h : ∃t∈withZero, ev t=scaled x y then h.choose else 0
  have spec (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) :
      tag x y∈withZero ∧ ev (tag x y)=scaled x y := by
    have h := known x hx y hy
    simpa only [tag,dif_pos h] using h.choose_spec
  let code (x : Plane) : Profile := (tag x a,tag x b,tag x c)
  have u (x : Plane) (hx : x∈A) : ev (f.U (code x))=coord a b x := by
    simp only [Frame.U,code,map_sub,map_add,(spec x hx a ha).2,(spec x hx b hb).2,hd,coord]
  have v (x : Plane) (hx : x∈A) : ev (f.V (code x))=coord a c x := by
    simp only [Frame.V,code,map_sub,map_add,(spec x hx a ha).2,(spec x hx c hc).2,he,coord]
  have pair (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) :
      ev (f.pair (code x) (code y))=ev f.den*scaled x y := by
    cases h : f.line with
    | false =>
      simpa only [Frame.pair,Frame.form,Frame.den,Frame.det,Frame.cross,h,Bool.false_eq_true,
        if_false,map_pow,map_mul,map_add,map_sub,map_ofNat,u x hx,u y hy,v x hx,v y hy,
        hd,he,hm,gram] using (full_identity a b c x y)
    | true =>
      have hline := (line h).2
      simpa only [Frame.pair,Frame.form,Frame.den,h,if_true,map_pow,map_mul,map_sub,
        map_ofNat,u x hx,u y hy,hd] using (line_identity a b x y (hline x hx) (hline y hy))
  have ua : f.U (code a)=0 := ev_inj ((u a ha).trans ((coord_origin a b).trans ev.map_zero.symm))
  have va : f.V (code a)=0 := ev_inj ((v a ha).trans ((coord_origin a c).trans ev.map_zero.symm))
  apply from_profiles A f nonzero grade code _ pair values
  intro x hx
  have norm : f.form (f.U (code x)) (f.V (code x))=f.den*(code x).1 := by
    apply ev_inj
    have h := pair x hx a ha
    simpa only [Frame.pair,ua,va,sub_zero,map_mul,code,(spec x hx a ha).2] using h
  have ok : f.valid (code x)=true := by
    apply Bool.and_eq_true.mpr
    refine ⟨?_,decide_eq_true norm⟩
    cases h : f.line with
    | false => simp
    | true =>
      have ca := (line h).1
      simp [code,ca]
  unfold Frame.pool
  refine List.mem_flatMap.mpr ⟨tag x a,(spec x hx a ha).1,List.mem_flatMap.mpr
    ⟨tag x b,(spec x hx b hb).1,List.mem_flatMap.mpr ⟨tag x c,(spec x hx c hc).1,?_⟩⟩⟩
  change code x∈(if f.valid (code x) then [code x] else [])
  simp [ok]

#print axioms from_profiles
#print axioms anchored
end Erdos132.QuadraticPalette
