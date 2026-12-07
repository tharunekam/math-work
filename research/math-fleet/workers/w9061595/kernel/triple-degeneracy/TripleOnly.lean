import DenseObstruction

namespace E19Density
open Finset

/-- The points joined to v by a triple of T. -/
private def partners (T : Family) (v : Point) : Finset Point :=
  (atPoint T v).biUnion fun e => e.erase v

private theorem partner_iff (T : Family) (v w : Point) :
    w ∈ partners T v ↔ w ≠ v ∧ ∃ e ∈ T, v ∈ e ∧ w ∈ e := by
  simp only [partners,atPoint,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_erase]
  aesop

private theorem partner_count (T : Family) (lin : Linear T)
    (three : ∀ e ∈ T, e.card = 3) (v : Point) :
    (partners T v).card = 2 * (atPoint T v).card := by
  classical
  have dis : Set.PairwiseDisjoint (↑(atPoint T v) : Set Block) (fun e => e.erase v) := by
    intro e he f hf ne
    have A := Finset.mem_filter.mp (show e ∈ atPoint T v from he)
    have B := Finset.mem_filter.mp (show f ∈ atPoint T v from hf)
    exact Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_erase.mp hx).1
      (Finset.card_le_one.mp (lin e A.1 f B.1 ne) _ (Finset.mem_inter.mpr
        ⟨(Finset.mem_erase.mp hx).2,(Finset.mem_erase.mp hy).2⟩) _ (Finset.mem_inter.mpr ⟨A.2,B.2⟩))
  calc
    _ = ∑ e ∈ atPoint T v, (e.erase v).card := Finset.card_biUnion dis
    _ = ∑ _e ∈ atPoint T v, (2 : Nat) := by
      apply Finset.sum_congr rfl
      intro e he
      have h := Finset.mem_filter.mp he
      rw [Finset.card_erase_of_mem h.2,three e h.1]
    _ = _ := by simp [Nat.mul_comm]

/-- Every nonempty linear triple family on eleven points has a triple meeting
at most ten others. Applying the theorem to every subfamily gives 10-degeneracy. -/
theorem low_triple (T : Family) (nonempty : T.Nonempty) (lin : Linear T)
    (three : ∀ e ∈ T, e.card = 3) : ∃ e ∈ T, E19Critical.degree T e ≤ 10 := by
  classical
  by_contra! minimum
  let D (v : Point) := (atPoint T v).card
  have countPartners (v : Point) : (partners T v).card = 2 * D v := partner_count T lin three v
  have partnerSubset (v : Point) : partners T v ⊆ Finset.univ.erase v :=
    fun x hx => Finset.mem_erase.mpr ⟨((partner_iff T v x).mp hx).1,Finset.mem_univ _⟩
  have upper (v : Point) : D v ≤ 5 := by
    have h := Finset.card_le_card (partnerSubset v)
    have total : ((Finset.univ : Finset Point).erase v).card = 10 := by simp
    have z := countPartners v
    omega
  have coversAll (v : Point) (full : D v = 5) : partners T v = Finset.univ.erase v := by
    apply Finset.eq_of_subset_of_card_le (partnerSubset v)
    rw [countPartners,full]
    simp
  have inTriple (e : Block) (he : e ∈ T) :
      (∀ x ∈ e, 4 ≤ D x) ∧
      (∀ x ∈ e, ∀ y ∈ e, x ≠ y → D x = 5 ∨ D y = 5) := by
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp (three e he)
    have adj := neighbor_bound T he
    have high := minimum e he
    change E19Critical.degree T e ≤ ∑ v ∈ e, (D v - 1) at adj
    rw [eq] at adj high ⊢
    simp [ab,ac,bc] at adj
    have A := upper a
    have B := upper b
    have C := upper c
    constructor
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> subst x <;> omega
    · intro x hx y hy ne
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
      rcases hx with h | h | h <;> subst x <;> rcases hy with h | h | h <;> subst y <;>
        first | exact False.elim (ne rfl) | omega
  obtain ⟨e,he⟩ := nonempty
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp (three e he)
  have ea : a ∈ e := by simp [eq]
  have eb : b ∈ e := by simp [eq]
  have someFull : ∃ v, D v = 5 := by
    rcases (inTriple e he).2 a ea b eb ab with h | h
    · exact ⟨a,h⟩
    · exact ⟨b,h⟩
  obtain ⟨v,hv⟩ := someFull
  have lower (x : Point) : 4 ≤ D x := by
    by_cases same : x = v
    · rw [same,hv]
      decide
    · have px : x ∈ partners T v := by rw [coversAll v hv]; simp [same]
      obtain ⟨_,f,hf,_,xf⟩ := (partner_iff T v x).mp px
      exact (inTriple f hf).1 x xf
  let full : Finset Point := univ.filter fun x => D x = 5
  have inFull (x : Point) : x ∈ full ↔ D x = 5 := by simp [full]
  have split (x : Point) : D x = 4 + (if x ∈ full then 1 else 0) := by
    by_cases h : x ∈ full
    · rw [if_pos h,(inFull x).mp h]
    · rw [if_neg h]
      have h' : D x ≠ 5 := fun k => h ((inFull x).mpr k)
      have hi := upper x
      have lo := lower x
      omega
  have mass : 3 * T.card = 44 + full.card := by
    have factors : (∑ e ∈ T,e.card) = 3 * T.card := by
      calc
        _ = ∑ _e ∈ T,(3:Nat) := Finset.sum_congr rfl three
        _ = _ := by simp [Nat.mul_comm]
    calc
      _ = ∑ x : Point,D x := factors.symm.trans (degree_sum T).symm
      _ = ∑ x : Point,(4 + (if x ∈ full then 1 else 0)) :=
        Finset.sum_congr rfl (fun x _ => split x)
      _ = _ := by simp [Finset.sum_add_distrib,← Finset.sum_filter]
  by_cases allFull : full = univ
  · have n : full.card = 11 := by simp [allFull]
    omega
  · obtain ⟨l,hl⟩ : ∃ l : Point,l ∉ full := by
      by_contra! h
      exact allFull (Finset.eq_univ_of_forall h)
    have nfull : D l ≠ 5 := fun z => hl ((inFull l).mpr z)
    have deg : D l = 4 := by have lo := lower l; have hi := upper l; omega
    have eqFull : partners T l = full := by
      ext x
      constructor
      · intro hx
        obtain ⟨ne,e,he,le',xe⟩ := (partner_iff T l x).mp hx
        exact (inFull x).mpr (((inTriple e he).2 l le' x xe ne.symm).resolve_left nfull)
      · intro hx
        have d := (inFull x).mp hx
        have ne : l ≠ x := fun e => hl (e ▸ hx)
        have h : l ∈ partners T x := by rw [coversAll x d]; simp [ne]
        obtain ⟨_,e,he,xe,le'⟩ := (partner_iff T x l).mp h
        exact (partner_iff T l x).mpr ⟨ne.symm,e,he,le',xe⟩
    have card := countPartners l
    rw [eqFull,deg] at card
    omega

#print axioms low_triple
end E19Density
