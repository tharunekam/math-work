import ThirdGradeEdgeCount
import ThirdGradeMatches

namespace Erdos132.ThirdGradeGeometry
open Finset Erdos132.PlanarGram Erdos132.ThirdGradeKernel
open scoped Classical

private theorem code_unique {p q : Pin} {x y : ℝ} (hp : Encodes p x y)
    (hq : Encodes q x y) : p=q := by
  have a : p.horizontal=q.horizontal := by exact_mod_cast hp.xcoord.trans hq.xcoord.symm
  have b : p.radical=q.radical := by exact_mod_cast hp.signed_square.trans hq.signed_square.symm
  cases p
  cases q
  congr

/-- Convert a real anchored configuration to an actual sublist of the
same finite pin pool used by the executable checker. -/
theorem anchored (A : Finset Plane) (palette : List Nat) (m d : Nat)
    (a b : Plane) (ha : a∈A) (hb : b∈A) (ab : a≠b)
    (mpos : 0<m) (hm : m∈palette) (hmDist : sqDist a b=m)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y →
      ∃ t∈palette, t≤m ∧ sqDist x y=t)
    (grade : paletteCheck palette d=true) :
    if d=0 then A.card≤4 else
    (A.offDiag.filter (fun e => sqDist e.1 e.2=(d:ℝ))).card≤2*A.card := by
  classical
  let allowed := palette.filter (fun t => decide (t≤m))
  let pool := candidates m allowed
  let p₀ : Pin := ⟨0,0⟩
  let p₁ : Pin := ⟨2*(m:ℤ),0⟩
  have u : p₀≠p₁ := by
    intro eq
    have h := congrArg Pin.horizontal eq
    change (0:ℤ)=2*(m:ℤ) at h
    omega
  have represented (x : Plane) (hx : x∈A) :
      ∃ p, Encodes p (horizontal a b x) (vertical a b x) ∧
        (x=a ∨ x=b ∨ p∈pool) := by
    by_cases xa : x=a
    · subst x
      exact ⟨p₀,anchor_left a b,Or.inl rfl⟩
    by_cases xb : x=b
    · subst x
      exact ⟨p₁,anchor_right a b m hmDist,Or.inr (Or.inl rfl)⟩
    obtain ⟨t,ht,leT,eqT⟩ := realizes x hx a ha xa
    obtain ⟨s,hs,leS,eqS⟩ := realizes x hx b hb xb
    obtain ⟨p,hp,rep⟩ := candidate hmDist eqT eqS allowed
      (List.mem_filter.mpr ⟨ht,decide_eq_true leT⟩)
      (List.mem_filter.mpr ⟨hs,decide_eq_true leS⟩)
    exact ⟨p,rep,Or.inr (Or.inr hp)⟩
  let f (x : Plane) : Pin := if hx : x∈A then (represented x hx).choose else p₀
  have data (x : Plane) (hx : x∈A) :
      Encodes (f x) (horizontal a b x) (vertical a b x) ∧
        (x=a ∨ x=b ∨ f x∈pool) := by
    simpa only [f,dif_pos hx] using (represented x hx).choose_spec
  have inj : Set.InjOn f (A : Set Plane) := by
    intro x hx y hy eq
    exact identical ab (data x hx).1 (eq.symm ▸ (data y hy).1)
  have fa : f a=p₀ := code_unique (data a ha).1 (anchor_left a b)
  have fb : f b=p₁ := code_unique (data b hb).1 (anchor_right a b m hmDist)
  let S := A.image f
  have p0 : p₀∈S := fa ▸ mem_image_of_mem f ha
  have p1 : p₁∈S := fb ▸ mem_image_of_mem f hb
  let wanted := (pool.filter (fun p => decide (p∈S ∧ p≠p₀ ∧ p≠p₁))).dedup
  have sub : wanted.Sublist pool := (List.dedup_sublist _).trans (List.filter_sublist ..)
  have membership (p : Pin) : p∈wanted ↔ p∈S ∧ p≠p₀ ∧ p≠p₁ := by
    change p∈(pool.filter _).dedup ↔ _
    simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h.1
    rcases (data x hx).2 with eq|eq|hp
    · exact False.elim (h.2.1 ((congrArg f eq).trans fa))
    · exact False.elim (h.2.2 ((congrArg f eq).trans fb))
    · exact hp
  have cl : wanted.Pairwise (fun p q => allowed.any (fun t => matches m t p q)=true) := by
    refine (List.nodup_dedup _).imp_of_mem ?_
    intro p q hp hq ne
    obtain ⟨x,hx,fx⟩ := mem_image.mp ((membership p).mp hp).1
    obtain ⟨y,hy,fy⟩ := mem_image.mp ((membership q).mp hq).1
    have xy : x≠y := fun eq => ne (fx.symm.trans ((congrArg f eq).trans fy))
    obtain ⟨t,ht,lt,eq⟩ := realizes x hx y hy xy
    exact List.any_eq_true.mpr ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true lt⟩,by
      rw [←fx,←fy]
      exact actual_match hmDist eq (data x hx).1 (data y hy).1⟩
  let anchors : List Pin := [p₀,p₁]
  let full := wanted.reverse++anchors
  have image_eq : S=full.toFinset := by
    ext p
    change p∈S ↔ p∈(wanted.reverse++[p₀,p₁]).toFinset
    simp only [List.mem_toFinset,List.mem_append,List.mem_reverse,List.mem_cons,
      List.not_mem_nil,or_false,membership]
    by_cases e : p=p₀
    · subst p
      simp [p0]
    by_cases e' : p=p₁
    · subst p
      simp [p1]
    simp [e,e']
  have nd : full.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨(List.nodup_reverse.mpr (List.nodup_dedup _)),?_,?_⟩
    · simpa [anchors] using u
    · intro p hp h
      have mem := (membership p).mp (List.mem_reverse.mp hp)
      simpa [anchors,mem.2.1,mem.2.2] using h
  have size : A.card=2+wanted.length := by
    calc A.card=S.card := (card_image_of_injOn inj).symm
         _=full.length := image_eq ▸ List.toFinset_card_of_nodup nd
         _=_ := by simp [full,anchors,Nat.add_comm]
  have check := palette_sound palette d m hm wanted sub cl grade
  by_cases dz : d=0
  · simpa [dz,size] using check
  · rw [if_neg dz] at check ⊢
    have base := anchors_ordered m d mpos
    have ext := ordered_extensions m d anchors wanted
    have budget : ordered m d S≤2*A.card := by
      rw [image_eq,size]
      change ordered m d full.toFinset≤_
      change ordered m d full.toFinset≤ordered m d anchors.toFinset+_ at ext
      change ordered m d anchors.toFinset≤_ at base
      change (if m=d then 1 else 0)+added m d anchors wanted≤2+wanted.length at check
      omega
    apply le_trans _ budget
    apply card_le_card_of_injOn (fun e : Plane×Plane => (f e.1,f e.2))
    · rintro ⟨x,y⟩ h
      obtain ⟨ha,eq⟩ := mem_filter.mp h
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp ha
      exact mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,fun h => ne (inj hx hy h)⟩,
        actual_match hmDist eq (data x hx).1 (data y hy).1⟩
    · rintro ⟨x,y⟩ h₁ ⟨v,w⟩ h₂ eq
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp h₁).1
      obtain ⟨hv,hw,_⟩ := mem_offDiag.mp (mem_filter.mp h₂).1
      exact Prod.ext (inj hx hv (congrArg Prod.fst eq)) (inj hy hw (congrArg Prod.snd eq))

#print axioms anchored
end Erdos132.ThirdGradeGeometry
