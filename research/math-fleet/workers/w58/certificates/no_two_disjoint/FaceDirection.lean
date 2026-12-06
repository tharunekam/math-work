import FaceLocalization

/-! Pairwise-intersecting empty-square types either have a common direction
or form a triangle. In the triangle case the prism rule transports all
three types to the same assignment outside the triangle. -/

namespace MathFleet.W58.FaceDirection

open FaceLocalization

section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem mem_moving (f : Face I) (i : I) : i ∈ moving f ↔ f i = none := by simp [moving]

omit [Fintype I] in
private theorem pair_with {s : Finset I} {a : I} (h : s.card = 2) (ha : a ∈ s) :
    ∃ b, a ≠ b ∧ s = {a,b} := by
  obtain ⟨x,y,hxy,hs⟩ := Finset.card_eq_two.mp h
  rw [hs, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with hx | hy
  · subst a
    exact ⟨y,hxy,hs⟩
  · subst a
    exact ⟨x,hxy.symm,by rw [hs]; ext i; simp [or_comm]⟩

omit [Fintype I] in
private theorem hits_pair {s : Finset I} {a b : I}
    (h : ∃ i ∈ s, i ∈ ({a,b} : Finset I)) : a ∈ s ∨ b ∈ s := by
  obtain ⟨i,hi,hp⟩ := h
  rw [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with he | he
  · exact Or.inl (he ▸ hi)
  · exact Or.inr (he ▸ hi)

private def clamp (S : Finset I) (f : Face I) : Face I :=
  fun i => if i ∈ S then some false else f i

omit [Fintype I] in
private theorem zero_one_axis (E : Finset (Face I)) (hp : HasPartners E)
    (a : I) (ha : ∀ q ∈ E, q a ≠ none) (f : Face I) (hf : f ∈ E) :
    Function.update f a (some false) ∈ E := by
  cases e : f a with
  | none => exact (ha f hf e).elim
  | some b =>
    cases b with
    | false =>
      have he : Function.update f a (some false) = f := by
        funext i
        by_cases hi : i = a
        · subst i
          simpa using e.symm
        · exact Function.update_of_ne hi _ _
      rwa [he]
    | true =>
      rcases hp f hf a true e with h | ⟨j,b,hj,h⟩
      · exact h
      · have hja : a ≠ j := by intro he; apply ha f hf; simpa only [he] using hj
        exact (ha _ h (by simp [cross, Function.update_of_ne hja])).elim

omit [Fintype I] in
private theorem align (E : Finset (Face I)) (hp : HasPartners E)
    (S : Finset I) (hn : ∀ s ∈ S, ∀ q ∈ E, q s ≠ none) (f : Face I) (hf : f ∈ E) :
    clamp S f ∈ E := by
  induction S using Finset.induction_on with
  | empty =>
    have he : clamp (∅ : Finset I) f = f := by
      funext i
      simp [clamp]
    exact he.symm ▸ hf
  | @insert a S ha ih =>
    have hS : ∀ s ∈ S, ∀ q ∈ E, q s ≠ none :=
      fun s hs => hn s (Finset.mem_insert_of_mem hs)
    have he := zero_one_axis E hp a (hn a (Finset.mem_insert_self _ _)) (clamp S f) (ih hS)
    have heq : Function.update (clamp S f) a (some false) = clamp (insert a S) f := by
      funext i
      by_cases h : i = a
      · subst i
        simp [clamp]
      · simp [clamp,h]
    rwa [heq] at he

private theorem option_at (t : Option Bool) :
    t = none ∨ t = some (t.getD false) := by cases t <;> simp

/-- Three faces of the three triangle types can be moved to a common
vertex whenever the other directions never move in the selected family. -/
private theorem triangle_corner (E : Finset (Face I)) (hp : HasPartners E)
    (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f g h : Face I) (hf : f ∈ E) (hg : g ∈ E) (hh : h ∈ E)
    (habf : moving f = {a,b}) (hbcg : moving g = {b,c}) (hach : moving h = {a,c})
    (hext : ∀ q ∈ E, moving q ⊆ ({a,b,c} : Finset I)) :
    ∃ x, 3 ≤ (incident E x).card := by
  classical
  let T : Finset I := {a,b,c}
  let S := Finset.univ \ T
  have hn : ∀ i ∈ S, ∀ q ∈ E, q i ≠ none := by
    intro i hi q hq hfree
    exact (Finset.mem_sdiff.mp hi).2 (hext q hq ((mem_moving q i).mpr hfree))
  have hm (q : Face I) (hq : q ∈ E) : clamp S q ∈ E := align E hp S hn q hq
  let x : Vertex I := fun i =>
    if i = a then (g a).getD false else if i = b then (h b).getD false
    else if i = c then (f c).getD false else false
  have point (q : Face I) (qa : q a = none ∨ q a = some (x a))
      (qb : q b = none ∨ q b = some (x b)) (qc : q c = none ∨ q c = some (x c)) :
      Through (clamp S q) x := by
    intro i
    by_cases ha : i = a
    · subst i
      simpa [clamp,S,T] using qa
    by_cases hb : i = b
    · subst i
      simpa [clamp,S,T] using qb
    by_cases hc : i = c
    · subst i
      simpa [clamp,S,T] using qc
    exact Or.inr (by simp [clamp,S,T,x,ha,hb,hc])
  have fa : f a = none := (mem_moving f a).mp (by simp [habf])
  have fb : f b = none := (mem_moving f b).mp (by simp [habf])
  have gb : g b = none := (mem_moving g b).mp (by simp [hbcg])
  have gc : g c = none := (mem_moving g c).mp (by simp [hbcg])
  have ha : h a = none := (mem_moving h a).mp (by simp [hach])
  have hc : h c = none := (mem_moving h c).mp (by simp [hach])
  have ga : g a ≠ none := by
    intro he
    have hv := (mem_moving g a).mpr he
    simp [hbcg,hab,hac] at hv
  have hb : h b ≠ none := by
    intro he
    have hv := (mem_moving h b).mpr he
    simp [hach,hab.symm,hbc] at hv
  have hF : Through (clamp S f) x := point f (Or.inl fa) (Or.inl fb)
    (by simpa [x,hac.symm,hbc.symm] using option_at (f c))
  have hG : Through (clamp S g) x := point g (by simpa [x] using option_at (g a))
    (Or.inl gb) (Or.inl gc)
  have hH : Through (clamp S h) x := point h (Or.inl ha)
    (by simpa [x,hab.symm] using option_at (h b)) (Or.inl hc)
  have fg : clamp S f ≠ clamp S g := by
    intro eq
    have he := congrFun eq a
    exact ga (by simpa [clamp,S,T,fa] using he.symm)
  have fh : clamp S f ≠ clamp S h := by
    intro eq
    have he := congrFun eq b
    exact hb (by simpa [clamp,S,T,fb] using he.symm)
  have gh : clamp S g ≠ clamp S h := by
    intro eq
    have he := congrFun eq b
    exact hb (by simpa [clamp,S,T,gb] using he.symm)
  have hs : ({clamp S f,clamp S g,clamp S h} : Finset (Face I)) ⊆ incident E x := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq
    · subst q
      exact Finset.mem_filter.mpr ⟨hm f hf,hF⟩
    · subst q
      exact Finset.mem_filter.mpr ⟨hm g hg,hG⟩
    · subst q
      exact Finset.mem_filter.mpr ⟨hm h hh,hH⟩
  have hcard : ({clamp S f,clamp S g,clamp S h} : Finset (Face I)).card = 3 := by
    simp [fg,fh,gh]
  exact ⟨x, hcard ▸ Finset.card_le_card hs⟩

/-- In a nonempty family of coordinate squares with the prism property
and at most two incidences per vertex, pairwise intersection of moving
types implies that a single direction moves in all selected squares. -/
theorem common_of_intersects (E : Finset (Face I)) (hne : E.Nonempty) (hp : HasPartners E)
    (hcap : ∀ x, (incident E x).card ≤ 2) (hsize : ∀ q ∈ E, (moving q).card = 2)
    (meet : ∀ q ∈ E, ∀ r ∈ E, ∃ i ∈ moving q, i ∈ moving r) :
    ∃ i, ∀ q ∈ E, i ∈ moving q := by
  classical
  by_contra hn
  push Not at hn
  have hit (q r : Face I) (hq : q ∈ E) (hr : r ∈ E) (x y : I)
      (hm : moving r = {x,y}) : x ∈ moving q ∨ y ∈ moving q := by
    have h := meet q hq r hr
    rw [hm] at h
    exact hits_pair h
  obtain ⟨f,hf⟩ := hne
  obtain ⟨a,b,hab,hF⟩ := Finset.card_eq_two.mp (hsize f hf)
  obtain ⟨g,hg,hga⟩ := hn a
  have gb := (hit g f hg hf a b hF).resolve_left hga
  obtain ⟨c,hbc,hG⟩ := pair_with (hsize g hg) gb
  have hac : a ≠ c := by
    intro h
    apply hga
    simp [hG,h]
  obtain ⟨h,hh,hhb⟩ := hn b
  have hha := (hit h f hh hf a b hF).resolve_right hhb
  have hhc := (hit h g hh hg b c hG).resolve_left hhb
  have hH : moving h = {a,c} := by
    have sub : ({a,c} : Finset I) ⊆ moving h := by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with he | he
      · simpa only [he] using hha
      · simpa only [he] using hhc
    exact (Finset.eq_of_subset_of_card_le sub (by rw [hsize h hh,Finset.card_pair hac])).symm
  have hext (q : Face I) (hq : q ∈ E) : moving q ⊆ ({a,b,c} : Finset I) := by
    intro i hi
    by_contra hout
    have hia : i ≠ a := by intro he; exact hout (by simp [he])
    have hib : i ≠ b := by intro he; exact hout (by simp [he])
    have hic : i ≠ c := by intro he; exact hout (by simp [he])
    obtain ⟨p,_,hQ⟩ := pair_with (hsize q hq) hi
    have hA := hit q f hq hf a b hF
    have hB := hit q g hq hg b c hG
    have hC := hit q h hq hh a c hH
    simp only [hQ,Finset.mem_insert,Finset.mem_singleton] at hA hB hC
    grind
  obtain ⟨x,hx⟩ := triangle_corner E hp a b c hab hac hbc f g h hf hg hh hF hG hH hext
  have hu := hcap x
  omega

/-- Abstract all-dimensional transfer. The only remaining local input is
the exclusion of disjoint moving types whose gap is zero or one. Their
coordinate span has dimension four or five. -/
theorem common_of_local_exclusion (E : Finset (Face I)) (hne : E.Nonempty)
    (hp : HasPartners E) (hcap : ∀ x, (incident E x).card ≤ 2)
    (hsize : ∀ q ∈ E, (moving q).card = 2)
    (localExclusion : ∀ f ∈ E, ∀ g ∈ E, Separate f g → (gap f g).card ≤ 1 → False) :
    ∃ i, ∀ q ∈ E, i ∈ moving q := by
  apply common_of_intersects E hne hp hcap hsize
  intro f hf g hg
  by_contra hx
  have hs : Separate f g := by
    intro i hfi hgi
    exact hx ⟨i,(mem_moving f i).mpr hfi,(mem_moving g i).mpr hgi⟩
  obtain ⟨q,hq,hsep,hbound⟩ := closest_incidence E hp g f hf hs
  have hcap' := hcap (far q g)
  exact localExclusion q hq g hg hsep (by omega)

end

#print axioms common_of_intersects
#print axioms common_of_local_exclusion

end MathFleet.W58.FaceDirection
