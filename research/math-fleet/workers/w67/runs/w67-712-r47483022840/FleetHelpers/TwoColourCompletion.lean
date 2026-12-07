import FleetHelpers.FullStarEnvelope

namespace FleetHelpers.TwoColourCompletion
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Enlarged (V : Type*) := Sum Bool V

def point (b : Bool) : Enlarged V := Sum.inl b
def oldVertex : V ↪ Enlarged V := ⟨Sum.inr,fun _ _ e => by injection e⟩
def old (S : Finset V) := S.map oldVertex
def oldPart (T : Finset (Enlarged V)) := univ.filter (fun v => (Sum.inr v : Enlarged V)∈T)
def one (d : Bool) (P : Finset V) := insert (point d) (old P)
def two (v : V) : Finset (Enlarged V) := {point false,point true,oldVertex v}
def pairs : Finset (Finset V) := (univ : Finset V).powersetCard 2
def completion (F : Finset (Finset V)) (red : Finset V → Bool) :=
  (F.image old∪pairs.image (fun P => one (red P) P))∪(univ : Finset V).image two

omit [Fintype V] [DecidableEq V] in
@[simp] theorem oldMem (v : V) (S : Finset V) : (oldVertex v∈old S) ↔ v∈S := by
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := mem_map.mp h
    exact oldVertex.injective eq ▸ hx
  · exact fun h => mem_map.mpr ⟨v,h,rfl⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem pointAbsent (b : Bool) (S : Finset V) : point b∉old S := by
  intro h
  obtain ⟨_,_,eq⟩ := mem_map.mp h
  cases eq

omit [Fintype V] [DecidableEq V] in
@[simp] theorem oldNePoint (x : V) (d : Bool) : oldVertex x≠point d := by
  intro h
  cases h

@[simp] theorem partsOld (T : Finset V) : oldPart (old T)=T := by
  ext x
  change x∈univ.filter (fun v => oldVertex v∈old T) ↔ x∈T
  simp only [mem_filter,mem_univ,true_and,oldMem]

@[simp] theorem partsOne (d : Bool) (P : Finset V) : oldPart (one d P)=P := by
  ext x
  change x∈univ.filter (fun v => oldVertex v∈one d P) ↔ x∈P
  simp only [mem_filter,mem_univ,true_and,one,mem_insert,oldNePoint,false_or,oldMem]

@[simp] theorem partsTwo (v : V) : oldPart (two v)={v} := by
  ext x
  change x∈univ.filter (fun y => oldVertex y∈two v) ↔ x∈{v}
  have inject : oldVertex x=oldVertex v ↔ x=v := oldVertex.injective.eq_iff
  simp only [mem_filter,mem_univ,true_and,two,mem_insert,mem_singleton,oldNePoint,false_or,inject]

omit [Fintype V] in
@[simp] theorem pointInOne (b d : Bool) (P : Finset V) : point b∈one d P ↔ b=d := by
  simp only [one,mem_insert,pointAbsent,or_false]
  exact ⟨fun h => Sum.inl.inj h,fun h => congrArg point h⟩

omit [Fintype V] in
@[simp] theorem pointInTwo (b : Bool) (v : V) : point b∈two v := by
  cases b <;> simp [two]
private theorem oldInj : Function.Injective (old (V:=V)) := fun _ _ eq => by
  simpa using congrArg oldPart eq
private theorem oneInj (f : Finset V → Bool) : Function.Injective (fun P => one (f P) P) := fun _ _ eq => by
  simpa using congrArg oldPart eq
private theorem twoInj : Function.Injective (two (V:=V)) := fun _ _ eq => by
  simpa using congrArg oldPart eq

theorem cardCompletion (F : Finset (Finset V)) (red : Finset V → Bool) :
    (completion F red).card=F.card+(Fintype.card V).choose 2+Fintype.card V := by
  classical
  have sep : Disjoint (F.image old) (pairs.image (fun P => one (red P) P)) := by
    apply disjoint_left.mpr
    intro T hA hB
    obtain ⟨S,_,rfl⟩ := mem_image.mp hA
    obtain ⟨P,_,hP⟩ := mem_image.mp hB
    exact pointAbsent (red P) S (hP ▸ (pointInOne _ _ P).2 rfl)
  have sep' : Disjoint (F.image old∪pairs.image (fun P => one (red P) P)) ((univ : Finset V).image two) := by
    apply disjoint_left.mpr
    intro T first both
    obtain ⟨v,_,rfl⟩ := mem_image.mp both
    rcases mem_union.mp first with h|h
    · obtain ⟨S,_,eq⟩ := mem_image.mp h
      exact pointAbsent false S (eq.symm ▸ pointInTwo false v)
    · obtain ⟨P,_,eq⟩ := mem_image.mp h
      have l := (pointInOne false _ P).mp (eq.symm ▸ pointInTwo false v)
      have r := (pointInOne true _ P).mp (eq.symm ▸ pointInTwo true v)
      cases l.trans r.symm
  rw [completion,card_union_of_disjoint sep',card_union_of_disjoint sep,
    card_image_of_injective _ oldInj,card_image_of_injective _ (oneInj red),
    card_image_of_injective _ twoInj,pairs,card_powersetCard,card_univ]

theorem uniform (F : Finset (Finset V)) (u : F.IsUniform 3) (red : Finset V → Bool) :
    (completion F red).IsUniform 3 := by
  intro T ht
  rcases mem_union.mp ht with first|both
  · rcases mem_union.mp first with anc|link
    · obtain ⟨S,hs,rfl⟩ := mem_image.mp anc
      simpa [old] using u S hs
    · obtain ⟨P,hP,rfl⟩ := mem_image.mp link
      rw [one,card_insert_of_notMem (pointAbsent _ _),old,card_map,(mem_powersetCard.mp hP).2]
  · obtain ⟨x,_,rfl⟩ := mem_image.mp both
    simp [two,point,oldVertex]

theorem fullCodegree (F : Finset (Finset V)) (red : Finset V → Bool) :
    (FleetHelpers.PairStarRestoration.coedges (completion F red) (point false) (point true)).card=Fintype.card V := by
  classical
  have same : FleetHelpers.PairStarRestoration.coedges (completion F red) (point false) (point true)=(univ : Finset V).image two := by
    ext T
    constructor
    · intro ht
      obtain ⟨edge,l,r⟩ := mem_filter.mp ht
      rcases mem_union.mp edge with once|both
      · rcases mem_union.mp once with oldCase|oneCase
        · obtain ⟨S,_,rfl⟩ := mem_image.mp oldCase
          exact (pointAbsent false S l).elim
        · obtain ⟨P,_,rfl⟩ := mem_image.mp oneCase
          cases ((pointInOne false _ P).mp l).trans ((pointInOne true _ P).mp r).symm
      · exact both
    · intro ht
      obtain ⟨v,_,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩),pointInTwo false v,pointInTwo true v⟩
  rw [same,card_image_of_injective _ twoInj,card_univ]

theorem oldMember (F : Finset (Finset V)) (red : Finset V → Bool) (S : Finset V) :
    old S∈completion F red ↔ S∈F := by
  constructor
  · intro hex
    rcases mem_union.mp hex with left|right
    · rcases mem_union.mp left with anc|lnk
      · obtain ⟨P,hP,eq⟩ := mem_image.mp anc
        exact oldInj eq ▸ hP
      · obtain ⟨P,_,eq⟩ := mem_image.mp lnk
        exact (pointAbsent (red P) S (eq ▸ (pointInOne _ _ P).2 rfl)).elim
    · obtain ⟨v,_,eq⟩ := mem_image.mp right
      exact (pointAbsent false S (eq ▸ pointInTwo false v)).elim
  · exact fun h => mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨S,h,rfl⟩))

theorem oneColour (F : Finset (Finset V)) (red : Finset V → Bool) (d : Bool) (P : Finset V)
    (h : one d P∈completion F red) : red P=d := by
  rcases mem_union.mp h with left|right
  · rcases mem_union.mp left with anc|lnk
    · obtain ⟨S,_,eq⟩ := mem_image.mp anc
      exact (pointAbsent d S (eq.symm ▸ (pointInOne d d P).2 rfl)).elim
    · obtain ⟨Q,_,eq⟩ := mem_image.mp lnk
      have ep : Q=P := by simpa using congrArg oldPart eq
      subst Q
      exact ((pointInOne d (red P) P).mp (eq.symm ▸ (pointInOne d d P).2 rfl)).symm
  · obtain ⟨v,_,eq⟩ := mem_image.mp right
    have hl := (pointInOne false d P).mp (eq ▸ pointInTwo false v)
    have hr := (pointInOne true d P).mp (eq ▸ pointInTwo true v)
    cases hl.trans hr.symm

def offRoots (Q : Finset (Enlarged V)) :=
  (if point false∈Q then 1 else 0)+(if point true∈Q then 1 else 0)

theorem oldCard (Q : Finset (Enlarged V)) :
    (oldPart Q).card+offRoots Q=Q.card := by
  classical
  have all : insert (point false) (insert (point true) (old (oldPart Q)))=
      insert (point false) (insert (point true) Q) := by
    ext x
    rcases x with b|v
    · cases b <;> simp [point]
    · change (oldVertex v∈insert (point false) (insert (point true) (old (oldPart Q)))) ↔
          (oldVertex v∈insert (point false) (insert (point true) Q))
      have hv : v∈oldPart Q ↔ oldVertex v∈Q := by
        change v∈univ.filter (fun z => oldVertex z∈Q) ↔ oldVertex v∈Q
        simp only [mem_filter,mem_univ,true_and]
      simp only [mem_insert,oldNePoint,false_or,oldMem,hv]
  have neq : (point false : Enlarged V)≠point true := by intro h; cases h
  have cOld : (old (oldPart Q)).card=(oldPart Q).card := card_map _
  have num := congrArg Finset.card all
  simp only [card_insert_eq_ite,mem_insert,neq,false_or,pointAbsent,ite_false,cOld] at num
  by_cases a : point false∈Q <;> by_cases b : point true∈Q <;>
    simp [offRoots,a,b] at num ⊢ <;> omega

theorem oldSub {Q : Finset (Enlarged V)} {P : Finset V} (p : P⊆oldPart Q) : old P⊆Q := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
  exact (mem_filter.mp (p hv)).2

/-- An old ordinary triple must contain an edge of each colour. -/
def bichromatic (F : Finset (Finset V)) (red : Finset V → Bool) :=
  ∀ T∈F,∀ d : Bool,∃ P∈T.powersetCard 2,red P≠d

theorem free (F : Finset (Finset V)) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (red : Finset V → Bool) (mixed : bichromatic F red) :
    ¬(completion F red).ContainsCompleteHypergraph 3 4 := by
  classical
  rintro ⟨Q,qsize,clique⟩
  let S := oldPart Q
  have counts := oldCard Q
  have oldEdge (T : Finset V) (hT : T⊆S) (size : T.card=3) : T∈F := by
    apply (oldMember F red T).mp
    exact clique (mem_powersetCard.mpr ⟨oldSub hT,by simpa [old] using size⟩)
  have colour (d : Bool) (root : point d∈Q) (P : Finset V) (hP : P∈S.powersetCard 2) : red P=d := by
    apply oneColour F red
    apply clique
    have data := mem_powersetCard.mp hP
    exact mem_powersetCard.mpr ⟨insert_subset root (oldSub data.1),by
      rw [one,card_insert_of_notMem (pointAbsent _ _),old,card_map,data.2]⟩
  by_cases l : point false∈Q <;> by_cases r : point true∈Q
  · have h2 : S.card=2 := by
      simp [offRoots,l,r,qsize] at counts
      change (oldPart Q).card=2
      omega
    have hp : S∈S.powersetCard 2 := mem_powersetCard.mpr ⟨subset_rfl,h2⟩
    have a := colour false l S hp
    have b := colour true r S hp
    cases a.symm.trans b
  · have h3 : S.card=3 := by
      simp [offRoots,l,r,qsize] at counts
      change (oldPart Q).card=3
      omega
    obtain ⟨P,hP,different⟩ := mixed S (oldEdge S subset_rfl h3) false
    exact different (colour false l P hP)
  · have h3 : S.card=3 := by
      simp [offRoots,l,r,qsize] at counts
      change (oldPart Q).card=3
      omega
    obtain ⟨P,hP,different⟩ := mixed S (oldEdge S subset_rfl h3) true
    exact different (colour true r P hP)
  · have h4 : S.card=4 := by simpa [S,offRoots,l,r,qsize] using counts
    exact safe ⟨S,h4,fun T hT => oldEdge T (mem_powersetCard.mp hT).1 (mem_powersetCard.mp hT).2⟩

#print axioms cardCompletion
#print axioms uniform
#print axioms fullCodegree
#print axioms oldMember
#print axioms oneColour
#print axioms oldCard
#print axioms free
end FleetHelpers.TwoColourCompletion
