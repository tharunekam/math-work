import FaceDirection

/-! Exact localization with both disjoint faces free to vary. -/

namespace MathFleet.W58.SharpFaceLocalization

open FaceLocalization FaceDirection

section
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem sep_symm {f g : Face I} (h : Separate f g) : Separate g f := by
  intro i hgi hfi
  exact h i hfi hgi

omit [DecidableEq I] in
private theorem gap_symm (f g : Face I) : gap f g = gap g f := by
  ext i
  simp only [in_gap]
  constructor <;> rintro ⟨hf,hg,hne⟩ <;> exact ⟨hg,hf,hne.symm⟩

/-- At a pair with globally minimal positive gap, a transverse exchange
at the second face forces one additional face at the first far corner. -/
theorem positive_gap (E : Finset (Face I)) (hp : HasPartners E) (f g : Face I)
    (hf : f ∈ E) (hg : g ∈ E) (hs : Separate f g) (hn : (gap f g).Nonempty)
    (hm : ∀ q ∈ E, ∀ p ∈ E, Separate q p → (gap f g).card ≤ (gap q p).card) :
    (gap f g).card + 2 ≤ (incident E (far f g)).card := by
  classical
  obtain ⟨r,hr⟩ := hn
  have hgf (p : Face I) (he : p ∈ E) (h : Separate p f) :
      (gap g f).card ≤ (gap p f).card := by
    rw [gap_symm g f,gap_symm p f]
    exact hm f hf p he (sep_symm h)
  have hr' : r ∈ gap g f := by rw [gap_symm]; exact hr
  obtain ⟨p,hpE,_,hpr,_,hpf,k,b,hgk,hpdef,hfb⟩ :=
    prism_step E hp g f hg (sep_symm hs) hgf r hr'
  have hfr := ((in_gap f g r).mp hr).1
  have hfk := (sep_symm hs) k hgk
  have hpk : p k = some b := by simp [hpdef,cross]
  have hk : k ∈ gap f p := (in_gap f p k).mpr
    ⟨hfk,by simp [hpk],fun hh => hfb (hh.trans hpk)⟩
  have hsub : gap f p ⊆ insert k ((gap f g).erase r) := by
    intro j hj
    by_cases hjk : j = k
    · exact Finset.mem_insert.mpr (Or.inl hjk)
    obtain ⟨hjf,hjp,hne⟩ := (in_gap f p j).mp hj
    have hjr : j ≠ r := by intro he; subst j; exact hjp hpr
    have hsame : p j = g j := by
      simp [hpdef,cross,Function.update_of_ne hjk,Function.update_of_ne hjr]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨hjr,(in_gap f g j).mpr ⟨hjf,hsame ▸ hjp,fun h => hne (h.trans hsame.symm)⟩⟩)
  have hc := Finset.card_le_card hsub
  have hci := Finset.card_insert_le k ((gap f g).erase r)
  have hce := Finset.card_erase_add_one hr
  have hle : (gap f p).card ≤ (gap f g).card := by omega
  have hmin (q : Face I) (hq : q ∈ E) (h : Separate q p) :=
    hle.trans (hm q hq p hpE h)
  obtain ⟨z,hz,hcorner,hzk,_⟩ :=
    prism_step E hp f p hf (sep_symm hpf) hmin k hk
  have heq : far f p = far f g := by
    funext j
    cases hj : f j with
    | some v => simp [far,hj]
    | none =>
      have hjk : j ≠ k := by intro he; exact hfk (he ▸ hj)
      have hjr : j ≠ r := by intro he; exact hfr (he ▸ hj)
      simp [far,hj,hpdef,cross,Function.update_of_ne hjk,Function.update_of_ne hjr]
  have hzin : z ∈ incident E (far f g) :=
    Finset.mem_filter.mpr ⟨hz,heq ▸ hcorner⟩
  have hzout : z ∉ cornerClass E f g := by
    intro h
    exact (Finset.mem_filter.mp h).2 k hzk hgk
  have hall : insert z (cornerClass E f g) ⊆ incident E (far f g) := by
    intro q hq
    rcases Finset.mem_insert.mp hq with he | he
    · simpa only [he] using hzin
    · exact (Finset.mem_filter.mp he).1
  have hcount := Finset.card_le_card hall
  rw [Finset.card_insert_of_notMem hzout] at hcount
  have hprev := min_corner_count E hp f g hf hs (fun q hq h => hm q hq g hg h)
  omega

omit [DecidableEq I] in
private theorem common_corner {f g : Face I} (h : gap f g = ∅) :
    ∃ x, Through f x ∧ Through g x := by
  let x : Vertex I := fun j => (f j).getD ((g j).getD false)
  refine ⟨x,?_,?_⟩
  · intro j
    cases hf : f j <;> simp [x,hf]
  · intro j
    have hn : j ∉ gap f g := by simp [h]
    cases hg : g j with
    | none => exact Or.inl rfl
    | some b =>
      apply Or.inr
      cases hf : f j with
      | none => simp [x, hf, hg]
      | some c =>
        have he : f j = g j := by
          by_contra hne
          exact hn ((in_gap f g j).mpr ⟨by simp [hf], by simp [hg], hne⟩)
        have hcb : c = b := Option.some.inj (hf.symm.trans (he.trans hg))
        simp [x, hf, hcb]

/-- For an incidence ceiling B, some disjoint square pair spans at most
B+2 coordinate directions. The two added units also cover gap zero. -/
theorem sharp_span (E : Finset (Face I)) (hp : HasPartners E) (B : Nat)
    (hb : ∀ x, (incident E x).card ≤ B) (h2 : ∀ f ∈ E, (moving f).card = 2)
    (f₀ g₀ : Face I) (hf₀ : f₀ ∈ E) (hg₀ : g₀ ∈ E) (hs₀ : Separate f₀ g₀) :
    ∃ f ∈ E, ∃ g ∈ E, Separate f g ∧ (gap f g).card + 2 ≤ B ∧
      ((moving f ∪ moving g) ∪ gap f g).card ≤ B + 2 := by
  classical
  let pairs := (E.product E).filter fun p => Separate p.1 p.2
  have hn : pairs.Nonempty :=
    ⟨(f₀,g₀),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf₀,hg₀⟩,hs₀⟩⟩
  obtain ⟨⟨f,g⟩,hfg,hm⟩ := pairs.exists_min_image (fun p => (gap p.1 p.2).card) hn
  obtain ⟨hmembers,hs⟩ := Finset.mem_filter.mp hfg
  obtain ⟨hf,hg⟩ := Finset.mem_product.mp hmembers
  have hmin (q : Face I) (hq : q ∈ E) (p : Face I) (he : p ∈ E) (h : Separate q p) :=
    hm (q,p) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq,he⟩,h⟩)
  have hgap : (gap f g).card + 2 ≤ B := by
    by_cases hn : (gap f g).Nonempty
    · exact (positive_gap E hp f g hf hg hs hn hmin).trans (hb _)
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨x,hxf,hxg⟩ := common_corner hz
    have hne : f ≠ g := by
      intro he
      have hcard := h2 f hf
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < (moving f).card)
      have hfi := (Finset.mem_filter.mp hi).2
      exact hs i hfi (he ▸ hfi)
    have hsub : ({f,g} : Finset (Face I)) ⊆ incident E x := by
      intro q hq
      rcases Finset.mem_insert.mp hq with he | he
      · subst q
        exact Finset.mem_filter.mpr ⟨hf,hxf⟩
      · have hqg := Finset.mem_singleton.mp he
        subst q
        exact Finset.mem_filter.mpr ⟨hg,hxg⟩
    have hcc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcc
    simpa only [hz,Finset.card_empty,Nat.zero_add] using hcc.trans (hb x)
  have hfg := Finset.card_union_le (moving f) (moving g)
  have hspan := Finset.card_union_le (moving f ∪ moving g) (gap f g)
  have hf2 := h2 f hf
  have hg2 := h2 g hg
  exact ⟨f,hf,g,hg,hs,hgap,by omega⟩

/-- With incidence at most two, dimension four alone is sufficient for
the global common-axis theorem. -/
theorem common_of_zero_gap_exclusion (E : Finset (Face I)) (hne : E.Nonempty)
    (hp : HasPartners E) (hb : ∀ x, (incident E x).card ≤ 2)
    (h2 : ∀ f ∈ E, (moving f).card = 2)
    (hx : ∀ f ∈ E, ∀ g ∈ E, Separate f g → gap f g = ∅ → False) :
    ∃ i, ∀ f ∈ E, i ∈ moving f := by
  apply common_of_intersects E hne hp hb h2
  intro f hf g hg
  by_contra hh
  have hs : Separate f g := by
    intro i hfi hgi
    exact hh ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi⟩⟩
  obtain ⟨u,hu,v,hv,he,hc,_⟩ := sharp_span E hp 2 hb h2 f g hf hg hs
  exact hx u hu v hv he (Finset.card_eq_zero.mp (by omega))

end

#print axioms positive_gap
#print axioms sharp_span
#print axioms common_of_zero_gap_exclusion

end MathFleet.W58.SharpFaceLocalization
