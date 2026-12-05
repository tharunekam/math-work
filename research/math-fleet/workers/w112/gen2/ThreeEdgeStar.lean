import Mathlib

/-! A three-edge graph covering three marked vertices, with no internal marked
edge and no unmarked leaf, is one star centered at an unmarked vertex. -/
namespace W112.ThreeEdgeStar
variable {V : Type*} [DecidableEq V]

theorem classify {A : Finset V} {E : Finset (Finset V)} (a3 : A.card=3) (e3 : E.card=3)
    (degree : ∀ e∈E,e.card=2) (outside : ∀ e∈E,¬e⊆A)
    (covers : ∀ a∈A,∃ e∈E,a∈e)
    (noLeaf : ∀ e∈E,∀ x∈e,x∉A → ∃ f∈E,f≠e ∧ x∈f) :
    ∃ x : V,x∉A ∧ E=A.image (fun a => ({a,x} : Finset V)) := by
  classical
  let pick (a : V) := if h : a∈A then (covers a h).choose else ∅
  have spec (a : V) (ha : a∈A) : pick a∈E ∧ a∈pick a := by
    simpa only [pick,dif_pos ha] using (covers a ha).choose_spec
  have pairEq {a b : V} {e : Finset V} (ab : a≠b) (ae : a∈e) (be : b∈e) (de : e.card=2) :
      {a,b}=e := Finset.eq_of_subset_of_card_le (Finset.insert_subset ae (Finset.singleton_subset_iff.mpr be))
        (by rw [Finset.card_pair ab,de])
  have inj : Set.InjOn pick (↑A : Set V) := by
    intro a ha b hb eq
    by_contra ne
    have eb : b∈pick a := eq ▸ (spec b hb).2
    have same := pairEq ne (spec a ha).2 eb (degree _ (spec a ha).1)
    apply outside _ (spec a ha).1
    rw [←same]
    exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have onto : A.image pick=E := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp ht
      exact eq ▸ (spec a ha).1
    · rw [Finset.card_image_of_injOn inj,a3,e3]
  have hasMark (e : Finset V) (he : e∈E) : ∃ a∈A,a∈e := by
    rw [←onto] at he
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp he
    exact ⟨a,ha,eq ▸ (spec a ha).2⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  obtain ⟨x,xa,xOut⟩ := Finset.not_subset.mp (outside (pick a) (spec a ha).1)
  have twoAt (y : V) (e : Finset V) (he : e∈E) (ye : y∈e) (yOut : y∉A) :
      2≤(E.filter (fun f => y∈f)).card := by
    obtain ⟨f,hf,fe,yf⟩ := noLeaf e he y ye yOut
    exact Finset.one_lt_card.mpr ⟨e,Finset.mem_filter.mpr ⟨he,ye⟩,f,
      Finset.mem_filter.mpr ⟨hf,yf⟩,fe.symm⟩
  have unique (y : V) (e : Finset V) (he : e∈E) (ye : y∈e) (yOut : y∉A) : y=x := by
    by_contra yx
    let L := E.filter (fun f => x∈f)
    let R := E.filter (fun f => y∈f)
    have lx : 2≤L.card := twoAt x _ (spec a ha).1 xa xOut
    have ly : 2≤R.card := twoAt y _ he ye yOut
    have dis : Disjoint L R := Finset.disjoint_left.mpr (by
      intro t ht1 ht2
      obtain ⟨old,xt⟩ := Finset.mem_filter.mp ht1
      have yt := (Finset.mem_filter.mp ht2).2
      have eq := pairEq yx yt xt (degree t old)
      obtain ⟨z,za,zt⟩ := hasMark t old
      rw [←eq] at zt
      rcases Finset.mem_insert.mp zt with zy|zx
      · exact yOut (zy ▸ za)
      · exact xOut (Finset.mem_singleton.mp zx ▸ za))
    have cap := Finset.card_le_card (show L ∪ R ⊆ E from
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint dis,e3] at cap
    omega
  have shape (b : V) (hb : b∈A) : pick b={b,x} := by
    obtain ⟨y,ye,yOut⟩ := Finset.not_subset.mp (outside _ (spec b hb).1)
    have eq := unique y _ (spec b hb).1 ye yOut
    have bx : b≠x := fun e => xOut (e ▸ hb)
    exact (pairEq bx (spec b hb).2 (eq ▸ ye) (degree _ (spec b hb).1)).symm
  refine ⟨x,xOut,?_⟩
  rw [←onto]
  exact Finset.image_congr shape

end W112.ThreeEdgeStar
