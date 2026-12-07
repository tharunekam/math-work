import FleetHelpers.TwoColourCompletion

namespace FleetHelpers.FullStarColourNecessity
open Finset FleetHelpers.TwoColourCompletion

variable {V : Type*} [Fintype V] [DecidableEq V]
def base (G : Finset (Finset (Enlarged V))) :=
  ((univ : Finset V).powersetCard 3).filter (fun T => old T∈G)
def red (G : Finset (Finset (Enlarged V))) (P : Finset V) :=
  decide (one true P∈G)
def covers (G : Finset (Finset (Enlarged V))) :=
  ∀ P∈(univ : Finset V).powersetCard 2,one true P∈G ∨ one false P∈G

theorem rootAvoids (G : Finset (Finset (Enlarged V))) (safe : ¬G.ContainsCompleteHypergraph 3 4)
    (T : Finset V) (ht : T∈base G) (d : Bool) :
    ¬∀ P∈T.powersetCard 2,one d P∈G := by
  classical
  intro cl
  obtain ⟨ht',oldT⟩ := mem_filter.mp ht
  have three := (mem_powersetCard.mp ht').2
  apply safe
  refine ⟨one d T,?_,?_⟩
  · rw [one,card_insert_of_notMem (pointAbsent _ _),old,card_map,three]
  · intro Q hQ
    obtain ⟨sub,count⟩ := mem_powersetCard.mp hQ
    by_cases contains : point d∈Q
    · have into : Q.erase (point d)⊆old T := by
        intro v hv
        exact (mem_insert.mp (sub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
      obtain ⟨P,hP,eq⟩ := subset_map_iff.mp into
      have sz : P.card=2 := by
        have cards := congrArg Finset.card eq
        rw [card_map,card_erase_of_mem contains,count] at cards
        omega
      have shape : one d P=Q := by
        change insert (point d) (P.map oldVertex)=Q
        rw [← eq,insert_erase contains]
      exact shape ▸ cl P (mem_powersetCard.mpr ⟨hP,sz⟩)
    · have into : Q⊆old T := by
        intro v hv
        exact (mem_insert.mp (sub hv)).resolve_left (fun eq => contains (eq ▸ hv))
      obtain ⟨P,hP,eq⟩ := subset_map_iff.mp into
      have sz : P.card=3 := by simpa only [card_map,count] using (congrArg Finset.card eq).symm
      have same : P=T := eq_of_subset_of_card_le hP (by omega)
      rw [same] at eq
      rw [eq]
      exact oldT

theorem oldIsBichromatic (G : Finset (Finset (Enlarged V))) (safe : ¬G.ContainsCompleteHypergraph 3 4)
    (allPairs : covers G) : bichromatic (base G) (red G) := by
  classical
  intro T ht b
  by_contra! constant
  apply rootAvoids G safe T ht b
  intro P hP
  have isPair : P∈(univ : Finset V).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hP).2⟩
  have same := constant P hP
  cases b with
  | true => exact of_decide_eq_true same
  | false =>
    rcases allPairs P isPair with hit|miss
    · have painted : red G P=true := decide_eq_true hit
      rw [painted] at same
      contradiction
    · exact miss

theorem equalityByParts {T U : Finset (Enlarged V)} (oldEqual : oldPart T=oldPart U)
    (roots : ∀ d : Bool,point d∈T ↔ point d∈U) : T=U := by
  ext v
  rcases v with d|x
  · exact roots d
  · have h : x∈oldPart T ↔ x∈oldPart U := by rw [oldEqual]
    simpa only [oldPart,mem_filter,mem_univ,true_and] using h

def rootLink (G : Finset (Finset (Enlarged V))) (d : Bool) :=
  (pairs (V:=V)).filter (fun P => one d P∈G)

theorem usedSlotCount (G : Finset (Finset (Enlarged V))) (u : G.IsUniform 3) :
    G.card≤(base G).card+(rootLink G false).card+(rootLink G true).card+Fintype.card V := by
  classical
  let A := (base G).image old
  let B := (rootLink G false).image (one false)
  let C := (rootLink G true).image (one true)
  let D := (univ : Finset V).image two
  have slot (T : Finset (Enlarged V)) (ht : T∈G) (d : Bool) (oneRoot : ∀ r : Bool,point r∈T ↔ r=d) :
      T∈(rootLink G d).image (one d) := by
    let P := oldPart T
    have eq : one d P=T := equalityByParts (by simp [P]) (by
      intro r
      rw [pointInOne,oneRoot])
    have raw := oldCard T
    have w := u T ht
    have n : P.card=2 := by
      change (oldPart T).card=2
      cases d <;> simp only [offRoots,oneRoot] at raw <;> norm_num at raw <;> omega
    exact mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,n⟩,eq.symm ▸ ht⟩,eq⟩
  have sub : G⊆((A∪B)∪C)∪D := by
    intro T ht
    have raw := oldCard T
    have n := u T ht
    by_cases l : point false∈T <;> by_cases r : point true∈T
    · have sz : (oldPart T).card=1 := by simp [offRoots,l,r] at raw; omega
      obtain ⟨v,eq⟩ := card_eq_one.mp sz
      have shape : two v=T := equalityByParts (by rw [partsTwo,eq]) (by
        intro d
        cases d <;> simp only [pointInTwo,l,r])
      exact mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,shape⟩)
    · have root : ∀ d : Bool,point d∈T ↔ d=false := by intro d; cases d <;> simp [l,r]
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (slot T ht false root)))
    · have root : ∀ d : Bool,point d∈T ↔ d=true := by intro d; cases d <;> simp [l,r]
      exact mem_union_left _ (mem_union_right _ (slot T ht true root))
    · have sz : (oldPart T).card=3 := by simpa [offRoots,l,r] using raw.trans n
      have shape : old (oldPart T)=T := equalityByParts (by simp) (by
        intro d
        cases d <;> simp only [pointAbsent,l,r])
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨oldPart T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,shape.symm ▸ ht⟩,shape⟩)))
  have top := card_le_card sub
  have p1 := card_union_le A B
  have p2 := card_union_le (A∪B) C
  have p3 := card_union_le ((A∪B)∪C) D
  have a : A.card≤(base G).card := card_image_le
  have b : B.card≤(rootLink G false).card := card_image_le
  have c : C.card≤(rootLink G true).card := card_image_le
  have d : D.card≤Fintype.card V := by
    have size : D.card≤(univ : Finset V).card := card_image_le
    simpa using size
  omega

theorem fullSeparate (G : Finset (Finset (Enlarged V))) (safe : ¬G.ContainsCompleteHypergraph 3 4)
    (full : ∀ v : V,two v∈G) : Disjoint (rootLink G false) (rootLink G true) := by
  classical
  let S := (univ : Finset V).map oldVertex
  let a : Enlarged V := point false
  let b : Enlarged V := point true
  have away : ∀ v∈S,v≠a ∧ v≠b := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact ⟨oldNePoint _ _,oldNePoint _ _⟩
  have eq : PairStarRestoration.restore G a b S=G := by
    apply union_eq_left.mpr
    intro T ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨x,_,rfl⟩ := mem_map.mp hv
    exact full x
  have separate := PairStarRestoration.independentOfSafe G a b S
    (by change (Sum.inl false : Bool ⊕ V) ≠ Sum.inl true; simp) away (eq.symm ▸ safe)
  apply disjoint_left.mpr
  intro P left right
  have pr := (mem_filter.mp left).1
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp pr).2
  have special := separate (oldVertex x) (mem_map.mpr ⟨x,mem_univ _,rfl⟩)
    (oldVertex y) (mem_map.mpr ⟨y,mem_univ _,rfl⟩) (fun h => xy (oldVertex.injective h))
  have shape (d : Bool) : PairStarRestoration.triple (point d) (oldVertex x) (oldVertex y)=one d {x,y} := by
    simp only [PairStarRestoration.triple,one,old,map_insert,map_singleton]
  rcases special with l|r
  · exact l ((shape false).symm ▸ (mem_filter.mp left).2)
  · exact r ((shape true).symm ▸ (mem_filter.mp right).2)

theorem atCapacity (G : Finset (Finset (Enlarged V))) (u : G.IsUniform 3)
    (safe : ¬G.ContainsCompleteHypergraph 3 4) (full : ∀ v : V,two v∈G)
    (tight : (base G).card+(Fintype.card V).choose 2+Fintype.card V≤G.card) :
    bichromatic (base G) (red G) := by
  classical
  have usage := usedSlotCount G u
  have sep := fullSeparate G safe full
  have subset : rootLink G false∪rootLink G true⊆pairs := union_subset (filter_subset _ _) (filter_subset _ _)
  have both := card_union_of_disjoint sep
  have total : (pairs (V:=V)).card=(Fintype.card V).choose 2 := by simp [pairs]
  have all := eq_of_subset_of_card_le subset (by omega)
  apply oldIsBichromatic G safe
  intro P hp
  have member : P∈rootLink G false∪rootLink G true := by rw [all]; exact hp
  rcases mem_union.mp member with l|r
  · exact Or.inr (mem_filter.mp l).2
  · exact Or.inl (mem_filter.mp r).2

end FleetHelpers.FullStarColourNecessity
