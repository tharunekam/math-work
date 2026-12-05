import FleetHelpers.RegistrationBasis
import FleetHelpers.MaskRenaming

namespace FleetHelpers.DictionaryBasis

open Finset FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks
open FleetHelpers.LinkGeometry FleetHelpers.MaskFamilies

private theorem pair_bounds (n : Nat) {p : List Nat} (hp : p ∈ pairs n) (a : Nat) (ha : a ∈ p) :
    a < n := by
  obtain ⟨i,hi,tail⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp tail
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact List.mem_range.mp hi
  · exact List.mem_range.mp (List.mem_filter.mp hj).1

theorem triple_card (n : Nat) {t : List Nat} (ht : t ∈ triples n) : (asEdge n t).card = 3 := by
  obtain ⟨a,ha,ab⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,bc⟩ := List.mem_flatMap.mp ab
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp bc
  have av : a < n := List.mem_range.mp ha
  have bv : b < n := List.mem_range.mp (List.mem_filter.mp hb).1
  have cv : c < n := List.mem_range.mp (List.mem_filter.mp hc).1
  have qab : a < b := of_decide_eq_true (List.mem_filter.mp hb).2
  have qbc : b < c := of_decide_eq_true (List.mem_filter.mp hc).2
  let x : Fin n := ⟨a,av⟩
  let y : Fin n := ⟨b,bv⟩
  let z : Fin n := ⟨c,cv⟩
  have e : asEdge n [a,b,c] = {x,y,z} := by
    ext v
    simp [asEdge,x,y,z,Fin.ext_iff]
  have xy : x ≠ y := Fin.ne_of_lt qab
  have qac : a < c := Nat.lt_trans qab qbc
  have xz : x ≠ z := Fin.ne_of_lt qac
  have yz : y ≠ z := Fin.ne_of_lt qbc
  simp [e,xy,xz,yz]

private theorem label_subset (n : Nat) (p t : List Nat) (hp : p ∈ pairs n) :
    p.all (fun i => decide (i ∈ t)) = true ↔ asEdge n p ⊆ asEdge n t := by
  constructor
  · intro h x hx
    exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true (List.all_eq_true.mp h _ (mem_filter.mp hx).2)⟩
  · intro h
    apply List.all_eq_true.mpr
    intro i hi
    let x : Fin n := ⟨i,pair_bounds n hp _ hi⟩
    exact decide_eq_true ((mem_filter.mp (h (mem_filter.mpr ⟨mem_univ x,hi⟩))).2)

private theorem face_sound (n : Nat) (t : List Nat) {i : Nat} (hi : i ∈ faces n t) :
    pairAt n i ⊆ asEdge n t := by
  obtain ⟨⟨p,j⟩,hz,eq⟩ := List.mem_map.mp hi
  change j = i at eq
  subst j
  obtain ⟨hpos,htest⟩ := List.mem_filter.mp hz
  have get : (pairs n)[i]? = some p := List.mk_mem_zipIdx_iff_getElem?.mp hpos
  have hp := List.mem_of_getElem? get
  have sub := (label_subset n p t hp).mp htest
  simpa [pairAt,pairRows,get] using sub

private theorem face_complete (n : Nat) (t : List Nat)
    (table : (pairRows n).toFinset = (univ : Finset (Fin n)).powersetCard 2)
    {e : Finset (Fin n)} (he : e ∈ (asEdge n t).powersetCard 2) :
    ∃ i ∈ faces n t, i < (pairRows n).length ∧ pairAt n i = e := by
  obtain ⟨esub,ecard⟩ := mem_powersetCard.mp he
  have hrow : e ∈ (pairRows n).toFinset := table.symm ▸ mem_powersetCard.mpr ⟨subset_univ _,ecard⟩
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hrow)
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hp
  have get : (pairs n)[i]? = some p := by simp [hi,eq]
  have test := (label_subset n p t hp).mpr esub
  refine ⟨i,List.mem_map.mpr ⟨(p,i),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr get,test⟩,rfl⟩,?_,?_⟩
  · simpa [pairRows] using hi
  · simp [pairAt,pairRows,get]

private theorem mem_corner_iff (n : Nat) (q : List Nat) (x : Fin n) :
    x ∈ corner n q ↔ ∃ i ∈ q, x ∈ pairAt n i := by
  induction q with
  | nil => simp [corner]
  | cons i q ih =>
    change x ∈ pairAt n i ∪ corner n q ↔ _
    simp [ih]

/-- Once the dictionary contains each actual pair exactly once, every triple
has the correct three faces. No masks or concrete vertex counts occur here. -/
theorem basis_of_pair_table (n : Nat) (distinct : (pairRows n).Nodup)
    (table : (pairRows n).toFinset = (univ : Finset (Fin n)).powersetCard 2) : Basis n := by
  refine ⟨distinct,table,?_⟩
  intro t ht
  refine ⟨?_,fun _ he => face_complete n t table he⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hin⟩ := (mem_corner_iff n _ x).mp hx
    exact face_sound n t hi hin
  · intro hx
    have card := triple_card n ht
    have pos : 0 < ((asEdge n t).erase x).card := by rw [card_erase_of_mem hx,card]; decide
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨hyx,hyE⟩ := mem_erase.mp hy
    have hpair : ({x,y} : Finset (Fin n)) ∈ (asEdge n t).powersetCard 2 := by
      apply mem_powersetCard.mpr
      exact ⟨by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hx hyE,
        by simp [Ne.symm hyx]⟩
    obtain ⟨i,hi,_,eq⟩ := face_complete n t table hpair
    exact (mem_corner_iff n _ x).mpr ⟨i,hi,eq ▸ mem_insert_self _ _⟩

#print axioms basis_of_pair_table
end FleetHelpers.DictionaryBasis
