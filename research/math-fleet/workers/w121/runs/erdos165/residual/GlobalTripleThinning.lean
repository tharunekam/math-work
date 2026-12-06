import Mathlib

namespace RamseyGlobalTripleThinning

variable {ι : Type*} [DecidableEq ι]

def Single (arc : ι → ι → Prop) (i j : ι) : Prop :=
  arc i j ∧ ¬ arc j i

def DegreeOne (arc : ι → ι → Prop) : Prop :=
  (∀ i j k, j ≠ i → k ≠ i → Single arc i j → Single arc i k → j = k) ∧
  (∀ i j k, j ≠ i → k ≠ i → Single arc j i → Single arc k i → j = k)

def Good (arc : ι → ι → Prop) (H : Finset ι) (i : ι) : Prop :=
  (∃ j ∈ H, j ≠ i ∧ arc i j ∧ arc j i) ∨
  (∃ j ∈ H, ∃ k ∈ H, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    arc i j ∧ arc j k ∧ arc k i)

theorem good_has_outgoing {arc : ι → ι → Prop} {H : Finset ι} {i : ι}
    (h : Good arc H i) : ∃ j ∈ H, j ≠ i ∧ arc i j := by
  rcases h with ⟨j,hj,hji,hij,_⟩ | ⟨j,hj,k,hk,hji,hki,hjk,hij,hjk',hki'⟩
  · exact ⟨j,hj,hji,hij⟩
  · exact ⟨j,hj,hji,hij⟩

theorem good_has_incoming {arc : ι → ι → Prop} {H : Finset ι} {i : ι}
    (h : Good arc H i) : ∃ j ∈ H, j ≠ i ∧ arc j i := by
  rcases h with ⟨j,hj,hji,_,hji'⟩ | ⟨j,hj,k,hk,hji,hki,hjk,hij,hjk',hki'⟩
  · exact ⟨j,hj,hji,hji'⟩
  · exact ⟨k,hk,hki,hki'⟩

/-- Without a doubled incidence, the two possible single directions are
exhaustive. Under the degree restriction any two such neighbors make
a directed triangle with the central vertex. -/
theorem pair_cycle (arc : ι → ι → Prop)
    (hsemi : ∀ i j, i ≠ j → arc i j ∨ arc j i)
    (hd : DegreeOne arc) {i j k : ι}
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k)
    (hbj : ¬ (arc i j ∧ arc j i)) (hbk : ¬ (arc i k ∧ arc k i)) :
    (arc i j ∧ arc j k ∧ arc k i) ∨
      (arc i k ∧ arc k j ∧ arc j i) := by
  have hj : Single arc i j ∨ Single arc j i := by
    rcases hsemi i j hji.symm with h | h
    · exact Or.inl ⟨h,fun h' => hbj ⟨h,h'⟩⟩
    · exact Or.inr ⟨h,fun h' => hbj ⟨h',h⟩⟩
  have hk : Single arc i k ∨ Single arc k i := by
    rcases hsemi i k hki.symm with h | h
    · exact Or.inl ⟨h,fun h' => hbk ⟨h,h'⟩⟩
    · exact Or.inr ⟨h,fun h' => hbk ⟨h',h⟩⟩
  rcases hj with hj | hj <;> rcases hk with hk | hk
  · exact False.elim (hjk (hd.1 i j k hji hki hj hk))
  · left
    refine ⟨hj.1,?_,hk.1⟩
    by_contra hn
    have hkj : Single arc k j :=
      ⟨(hsemi j k hjk).resolve_left hn,hn⟩
    exact hji (hd.1 k i j hki.symm hjk hk hkj).symm
  · right
    refine ⟨hk.1,?_,hj.1⟩
    by_contra hn
    have hjk' : Single arc j k :=
      ⟨(hsemi k j hjk.symm).resolve_left hn,hn⟩
    exact hki (hd.1 j i k hji.symm hjk.symm hj hjk').symm
  · exact False.elim (hjk (hd.2 i j k hji hki hj hk))

theorem good_of_two (arc : ι → ι → Prop)
    (hsemi : ∀ i j, i ≠ j → arc i j ∨ arc j i)
    (hd : DegreeOne arc) {H : Finset ι} {i j k : ι}
    (hj : j ∈ H) (hk : k ∈ H)
    (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    Good arc H i := by
  classical
  by_cases hb : ∃ z ∈ H, z ≠ i ∧ arc i z ∧ arc z i
  · exact Or.inl hb
  · have hbj : ¬ (arc i j ∧ arc j i) := by
      intro h
      exact hb ⟨j,hj,hji,h.1,h.2⟩
    have hbk : ¬ (arc i k ∧ arc k i) := by
      intro h
      exact hb ⟨k,hk,hki,h.1,h.2⟩
    rcases pair_cycle arc hsemi hd hji hki hjk hbj hbk with h | h
    · exact Or.inr ⟨j,hj,k,hk,hji,hki,hjk,h.1,h.2.1,h.2.2⟩
    · exact Or.inr ⟨k,hk,j,hj,hki,hji,hjk.symm,h.1,h.2.1,h.2.2⟩

/-- The exact all-triples obstruction: single arcs must have at most
one incoming and at most one outgoing neighbor at every slot. -/
theorem all_triples_good_iff_degree_one (arc : ι → ι → Prop)
    (hsemi : ∀ i j, i ≠ j → arc i j ∨ arc j i) :
    (∀ p q r, p ≠ q → p ≠ r → q ≠ r →
      ∀ i, Good arc ({p,q,r} : Finset ι) i) ↔ DegreeOne arc := by
  classical
  constructor
  · intro h
    constructor
    · intro i j k hji hki hj hk
      by_contra hn
      obtain ⟨z,hz,hzi,haz⟩ :=
        good_has_incoming (h i j k hji.symm hki.symm hn i)
      have hz' : z = i ∨ z = j ∨ z = k := by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hz
      rcases hz' with he | he | he
      · exact hzi he
      · subst z
        exact hj.2 haz
      · subst z
        exact hk.2 haz
    · intro i j k hji hki hj hk
      by_contra hn
      obtain ⟨z,hz,hzi,haz⟩ :=
        good_has_outgoing (h i j k hji.symm hki.symm hn i)
      have hz' : z = i ∨ z = j ∨ z = k := by
        simpa only [Finset.mem_insert,Finset.mem_singleton] using hz
      rcases hz' with he | he | he
      · exact hzi he
      · subst z
        exact hj.2 haz
      · subst z
        exact hk.2 haz
  · intro hd p q r hpq hpr hqr i
    by_cases hip : i = p
    · subst i
      exact good_of_two arc hsemi hd (H := ({p,q,r} : Finset ι))
        (j := q) (k := r) (by simp) (by simp) hpq.symm hpr.symm hqr
    · by_cases hiq : i = q
      · subst i
        exact good_of_two arc hsemi hd (H := ({p,q,r} : Finset ι))
          (j := p) (k := r) (by simp) (by simp) hpq hqr.symm hpr
      · exact good_of_two arc hsemi hd (H := ({p,q,r} : Finset ι))
          (j := p) (k := q) (by simp) (by simp) hip.symm hiq.symm hpq

/-- Independent sets after deleting both endpoints and t_H. The
three sets encode the selected t-, x- and y-slots respectively. -/
def Residual (arc : ι → ι → Prop) (S H T X Y : Finset ι) : Prop :=
  T ⊆ S \ H ∧ X ⊆ S ∧ Y ⊆ S ∧
  Disjoint T X ∧ Disjoint T Y ∧
  (∀ i ∈ X, ∀ j ∈ Y, ¬ arc i j)

theorem rank_cap_of_good (arc : ι → ι → Prop) (S H T X Y : Finset ι)
    (hsemi : ∀ i j, i ≠ j → arc i j ∨ arc j i)
    (hH : H ⊆ S) (hgood : ∀ i ∈ S, Good arc H i)
    (h : Residual arc S H T X Y) :
    T.card + X.card + Y.card ≤ S.card := by
  classical
  rcases h with ⟨hT,hX,hY,hTX,hTY,hcross⟩
  have hd : (X ∩ Y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hn
    obtain ⟨hiX,hiY⟩ := Finset.mem_inter.mp hi
    obtain ⟨hjX,hjY⟩ := Finset.mem_inter.mp hj
    rcases hsemi i j hn with he | he
    · exact hcross i hiX j hjY he
    · exact hcross j hjX i hiY he
  have hdis : Disjoint T (X ∪ Y) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    rcases Finset.mem_union.mp hz' with hx | hy
    · exact Finset.disjoint_left.mp hTX hz hx
    · exact Finset.disjoint_left.mp hTY hz hy
  have hsub : T ∪ (X ∪ Y) ⊆ S := by
    intro z hz
    rcases Finset.mem_union.mp hz with ht | hxy
    · exact (Finset.mem_sdiff.mp (hT ht)).1
    · rcases Finset.mem_union.mp hxy with hx | hy
      · exact hX hx
      · exact hY hy
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hc
  have hxy := Finset.card_union_add_card_inter X Y
  by_contra! hn
  have hpos : 0 < (X ∩ Y).card := by omega
  have hcover : T ∪ (X ∪ Y) = S := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_union_of_disjoint hdis]
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨hiX,hiY⟩ := Finset.mem_inter.mp hi
  have hcoverH : ∀ j ∈ H, j ∈ X ∨ j ∈ Y := by
    intro j hj
    have hjs := hH hj
    rw [← hcover] at hjs
    rcases Finset.mem_union.mp hjs with ht | hxy'
    · exact False.elim ((Finset.mem_sdiff.mp (hT ht)).2 hj)
    · exact Finset.mem_union.mp hxy'
  rcases hgood i (hX hiX) with ⟨j,hj,_,hij,hji⟩ |
      ⟨j,hj,k,hk,_,_,_,hij,hjk,hki⟩
  · rcases hcoverH j hj with hx | hy
    · exact hcross j hx i hiY hji
    · exact hcross i hiX j hy hij
  · have hx : j ∈ X := by
      rcases hcoverH j hj with hx | hy
      · exact hx
      · exact False.elim (hcross i hiX j hy hij)
    have hy : k ∈ Y := by
      rcases hcoverH k hk with hx' | hy
      · exact False.elim (hcross k hx' i hiY hki)
      · exact hy
    exact hcross j hx k hy hjk

/-- If a slot fails the local criterion, construct an explicit
independent set of size r+1. This is the converse rank witness. -/
theorem witness_of_not_good (arc : ι → ι → Prop) (S H : Finset ι)
    (hsemi : ∀ i j, i ≠ j → arc i j ∨ arc j i)
    (hloop : ∀ i, ¬ arc i i) (hH : H ⊆ S) {i : ι}
    (hi : i ∈ S) (hbad : ¬ Good arc H i) :
    ∃ T X Y : Finset ι, Residual arc S H T X Y ∧
      T.card + X.card + Y.card = S.card + 1 := by
  classical
  let X0 := (H.erase i).filter (fun j => arc i j)
  let Y0 := (H.erase i).filter (fun j => ¬ arc i j)
  let R := insert i H
  let T := S \ R
  let X := insert i X0
  let Y := insert i Y0
  have hR : R ⊆ S := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hH hj
  have hX0 : ∀ j ∈ X0, j ∈ H ∧ j ≠ i ∧ arc i j := by
    intro j hj
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hj
    obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hm
    exact ⟨hh,hne,ha⟩
  have hY0 : ∀ j ∈ Y0, j ∈ H ∧ j ≠ i ∧ ¬ arc i j := by
    intro j hj
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hj
    obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hm
    exact ⟨hh,hne,ha⟩
  have hXR : X ⊆ R := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((hX0 j hj).1)
  have hYR : Y ⊆ R := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((hY0 j hj).1)
  have hT : T ⊆ S \ H := by
    intro j hj
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr ⟨hs,fun hh => hn (Finset.mem_insert_of_mem hh)⟩
  have hTX : Disjoint T X := by
    rw [Finset.disjoint_left]
    intro j hj hx
    exact (Finset.mem_sdiff.mp hj).2 (hXR hx)
  have hTY : Disjoint T Y := by
    rw [Finset.disjoint_left]
    intro j hj hy
    exact (Finset.mem_sdiff.mp hj).2 (hYR hy)
  have hcross : ∀ j ∈ X, ∀ k ∈ Y, ¬ arc j k := by
    intro j hj k hk
    rcases Finset.mem_insert.mp hj with rfl | hj <;>
      rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hloop i
    · exact (hY0 k hk).2.2
    · intro ha
      obtain ⟨hh,hne,hij⟩ := hX0 j hj
      exact hbad (Or.inl ⟨j,hh,hne,hij,ha⟩)
    · intro ha
      obtain ⟨hjH,hjne,hij⟩ := hX0 j hj
      obtain ⟨hkH,hkne,hnk⟩ := hY0 k hk
      have hki := (hsemi i k hkne.symm).resolve_left hnk
      have hjk : j ≠ k := by
        intro he
        subst k
        exact hnk hij
      exact hbad (Or.inr ⟨j,hjH,k,hkH,hjne,hkne,hjk,hij,ha,hki⟩)
  have hxy : X0 ∪ Y0 = H.erase i := by
    ext j
    simp only [X0,Y0,Finset.mem_union,Finset.mem_filter]
    tauto
  have hdis : Disjoint X0 Y0 := by
    rw [Finset.disjoint_left]
    intro j hj hk
    exact (hY0 j hk).2.2 (hX0 j hj).2.2
  have hxyc : X0.card + Y0.card = (H.erase i).card := by
    rw [← Finset.card_union_of_disjoint hdis,hxy]
  have hR' : insert i (H.erase i) = R := by
    ext j
    simp only [R,Finset.mem_insert,Finset.mem_erase]
    tauto
  have hRc : R.card = (H.erase i).card + 1 := by
    rw [← hR']
    exact Finset.card_insert_of_notMem (by simp)
  have hXc : X.card = X0.card + 1 := by
    exact Finset.card_insert_of_notMem (by simp [X0])
  have hYc : Y.card = Y0.card + 1 := by
    exact Finset.card_insert_of_notMem (by simp [Y0])
  have hTc : T.card + R.card = S.card :=
    Finset.card_sdiff_add_card_eq_card hR
  exact ⟨T,X,Y,⟨hT,fun j hj => hR (hXR hj),fun j hj => hR (hYR hj),
    hTX,hTY,hcross⟩,by omega⟩

theorem rank_cap_iff_good (arc : ι → ι → Prop) (S H : Finset ι)
    (hsemi : ∀ i j, i ≠ j → arc i j ∨ arc j i)
    (hloop : ∀ i, ¬ arc i i) (hH : H ⊆ S) :
    (∀ T X Y, Residual arc S H T X Y →
      T.card + X.card + Y.card ≤ S.card) ↔
    (∀ i ∈ S, Good arc H i) := by
  constructor
  · intro h i hi
    by_contra hn
    obtain ⟨T,X,Y,hr,hc⟩ := witness_of_not_good arc S H hsemi hloop hH hi hn
    have hb := h T X Y hr
    omega
  · intro h T X Y hr
    exact rank_cap_of_good arc S H T X Y hsemi hH h hr

/-- Exact graph-model classification for all triple punctures. -/
theorem all_triple_rank_caps_iff_degree_one [Fintype ι]
    (arc : ι → ι → Prop)
    (hsemi : ∀ i j, i ≠ j → arc i j ∨ arc j i)
    (hloop : ∀ i, ¬ arc i i) :
    (∀ p q r, p ≠ q → p ≠ r → q ≠ r → ∀ T X Y,
      Residual arc (Finset.univ : Finset ι) {p,q,r} T X Y →
      T.card + X.card + Y.card ≤ (Finset.univ : Finset ι).card) ↔
    DegreeOne arc := by
  classical
  constructor
  · intro h
    apply (all_triples_good_iff_degree_one arc hsemi).mp
    intro p q r hpq hpr hqr i
    exact (rank_cap_iff_good arc Finset.univ {p,q,r} hsemi hloop
      (by simp)).mp (h p q r hpq hpr hqr) i (by simp)
  · intro hd p q r hpq hpr hqr
    apply (rank_cap_iff_good arc Finset.univ {p,q,r} hsemi hloop (by simp)).mpr
    intro i _
    exact (all_triples_good_iff_degree_one arc hsemi).mpr hd p q r hpq hpr hqr i

/-- Number of singly oriented ordered pairs, counted by their tails,
is at most the number of slots. -/
theorem single_count_bound (arc : ι → ι → Prop) (S : Finset ι)
    [DecidableRel arc] (hd : DegreeOne arc) :
    ∑ i ∈ S, (S.filter (fun j => j ≠ i ∧ arc i j ∧ ¬ arc j i)).card ≤ S.card := by
  calc
    ∑ i ∈ S, (S.filter (fun j => j ≠ i ∧ arc i j ∧ ¬ arc j i)).card
        ≤ ∑ _i ∈ S, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.card_le_one.mpr
      intro j hj k hk
      obtain ⟨_,hji,hj'⟩ := Finset.mem_filter.mp hj
      obtain ⟨_,hki,hk'⟩ := Finset.mem_filter.mp hk
      exact hd.1 i j k hji hki hj' hk'
    _ = S.card := by simp

#print axioms good_has_outgoing
#print axioms good_has_incoming
#print axioms pair_cycle
#print axioms good_of_two
#print axioms all_triples_good_iff_degree_one
#print axioms rank_cap_of_good
#print axioms witness_of_not_good
#print axioms rank_cap_iff_good
#print axioms all_triple_rank_caps_iff_degree_one
#print axioms single_count_bound

end RamseyGlobalTripleThinning
