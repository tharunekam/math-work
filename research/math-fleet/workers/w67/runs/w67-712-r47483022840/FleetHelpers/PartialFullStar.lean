import FleetHelpers.FullStarDeficit

namespace FleetHelpers.PartialFullStar
open Finset FleetHelpers.TwoColourCompletion FleetHelpers.FullStarColourNecessity FleetHelpers.FullStarStability

variable {V : Type*} [Fintype V] [DecidableEq V]

def rootEdge (paint : Finset V→Bool) (P : Finset V) := one (paint P) P

def partialFamily (F : Finset (Finset V)) (paint : Finset V→Bool) (U : Finset (Finset V)) :=
  completion F paint \ U.image (rootEdge paint)

def mixedOff (F : Finset (Finset V)) (paint : Finset V→Bool) (U : Finset (Finset V)) :=
  ∀ T∈F,∀ d : Bool,∃ P∈T.powersetCard 2,P∈U ∨ paint P≠d

theorem rootInjective (paint : Finset V→Bool) : Function.Injective (rootEdge paint) := by
  intro P Q eq
  simpa only [rootEdge,partsOne] using congrArg oldPart eq

theorem partialCard (F : Finset (Finset V)) (paint : Finset V→Bool) (U : Finset (Finset V))
    (hU : U⊆pairs) :
    (partialFamily F paint U).card+U.card=F.card+(Fintype.card V).choose 2+Fintype.card V := by
  classical
  have sub : U.image (rootEdge paint)⊆completion F paint := by
    intro T ht
    obtain ⟨P,hP,rfl⟩ := mem_image.mp ht
    exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨P,hU hP,rfl⟩))
  have bound := card_le_card sub
  have left : (partialFamily F paint U).card=
      (completion F paint).card-(U.image (rootEdge paint)).card := card_sdiff_of_subset sub
  rw [card_image_of_injective U (rootInjective paint),cardCompletion] at bound left
  omega

theorem oldMemberPartial (F : Finset (Finset V)) (paint : Finset V→Bool) (U : Finset (Finset V)) (T : Finset V) :
    old T∈partialFamily F paint U ↔ T∈F := by
  classical
  constructor
  · intro h
    exact (oldMember F paint T).mp (mem_sdiff.mp h).1
  · intro h
    refine mem_sdiff.mpr ⟨(oldMember F paint T).mpr h,?_⟩
    rintro ht
    obtain ⟨P,_,eq⟩ := mem_image.mp ht
    exact pointAbsent (paint P) T (eq ▸ (pointInOne _ _ P).2 rfl)

theorem bothPartial (F : Finset (Finset V)) (paint : Finset V→Bool) (U : Finset (Finset V)) (v : V) :
    two v∈partialFamily F paint U := by
  classical
  refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩),?_⟩
  rintro ht
  obtain ⟨P,_,eq⟩ := mem_image.mp ht
  change one (paint P) P=two v at eq
  have left := (pointInOne false (paint P) P).mp (by rw [eq]; exact pointInTwo false v)
  have right := (pointInOne true (paint P) P).mp (by rw [eq]; exact pointInTwo true v)
  cases left.trans right.symm

theorem safePartial (F : Finset (Finset V)) (safe : ¬F.ContainsCompleteHypergraph 3 4)
    (paint : Finset V→Bool) (U : Finset (Finset V)) (mixed : mixedOff F paint U) :
    ¬(partialFamily F paint U).ContainsCompleteHypergraph 3 4 := by
  classical
  rintro ⟨Q,qsize,clique⟩
  let S := oldPart Q
  have counts := oldCard Q
  have oldEdge (T : Finset V) (hT : T⊆S) (size : T.card=3) : T∈F := by
    apply (oldMemberPartial F paint U T).mp
    exact clique (mem_powersetCard.mpr ⟨oldSub hT,by simpa [old] using size⟩)
  have colour (d : Bool) (atRoot : point d∈Q) (P : Finset V) (hP : P∈S.powersetCard 2) :
      paint P=d ∧ P∉U := by
    have data := mem_powersetCard.mp hP
    have used : one d P ∈ partialFamily F paint U := clique (mem_powersetCard.mpr
      ⟨insert_subset atRoot (oldSub data.1),by
       rw [one,card_insert_of_notMem (pointAbsent _ _),old,card_map,data.2]⟩)
    have col := oneColour F paint d P (mem_sdiff.mp used).1
    refine ⟨col,?_⟩
    intro missed
    exact (mem_sdiff.mp used).2 (mem_image.mpr ⟨P,missed,by simp only [rootEdge,col]⟩)
  have singleRoot (d : Bool) (inQ : point d∈Q) (h3 : S.card=3) : False := by
    obtain ⟨P,hP,bad⟩ := mixed S (oldEdge S subset_rfl h3) d
    have actual := colour d inQ P hP
    exact bad.elim actual.2 (fun away => away actual.1)
  by_cases l : point false∈Q <;> by_cases r : point true∈Q
  · have h2 : S.card=2 := by
      simp [offRoots,l,r,qsize] at counts
      change (oldPart Q).card=2
      omega
    have hp : S∈S.powersetCard 2 := mem_powersetCard.mpr ⟨subset_rfl,h2⟩
    cases (colour false l S hp).1.symm.trans (colour true r S hp).1
  · apply singleRoot false l
    simp [offRoots,l,r,qsize] at counts
    change (oldPart Q).card=3
    omega
  · apply singleRoot true r
    simp [offRoots,l,r,qsize] at counts
    change (oldPart Q).card=3
    omega
  · have h4 : S.card=4 := by simpa [S,offRoots,l,r,qsize] using counts
    exact safe ⟨S,h4,fun T hT => oldEdge T (mem_powersetCard.mp hT).1 (mem_powersetCard.mp hT).2⟩

theorem mixedUnused (G : Finset (Finset (Enlarged V))) (safe : ¬G.ContainsCompleteHypergraph 3 4) :
    mixedOff (base G) (red G) (unused G) := by
  classical
  intro T ht d
  by_cases lost : ∃ P∈T.powersetCard 2,P∈unused G
  · obtain ⟨P,hP,miss⟩ := lost
    exact ⟨P,hP,Or.inl miss⟩
  · have sub : ({T} : Finset (Finset V))⊆base G := singleton_subset_iff.mpr ht
    have coloured := survivingTriples G safe {T} sub (by
      intro Q hQ P hP hit
      have eq := mem_singleton.mp hQ
      subst Q
      exact lost ⟨P,hP,hit⟩)
    obtain ⟨P,hP,col⟩ := coloured T (mem_singleton_self T) d
    exact ⟨P,hP,Or.inr col⟩

/-- Exact finite variational principle at a fixed old ordinary family.
There is a full star at deficiency at most d if and only if d pairs suffice
to hit all monochromatic ordinary triangles under some two-colouring. -/
theorem prescribedLossIff (F : Finset (Finset V)) (u : F.IsUniform 3)
    (noClique : ¬F.ContainsCompleteHypergraph 3 4) (d : ℕ) :
    (∃ G : Finset (Finset (Enlarged V)), G.IsUniform 3 ∧ ¬G.ContainsCompleteHypergraph 3 4 ∧
      (∀ v : V,two v∈G) ∧ base G=F ∧ F.card+(Fintype.card V).choose 2+Fintype.card V≤G.card+d)
      ↔ ∃ (paint : Finset V→Bool) (U : Finset (Finset V)),U⊆pairs ∧ U.card≤d ∧ mixedOff F paint U := by
  classical
  constructor
  · rintro ⟨G,unif,safe,full,oldEq,loss⟩
    rw [←oldEq] at loss ⊢
    exact ⟨red G,unused G,sdiff_subset,unusedBound G unif safe full d loss,mixedUnused G safe⟩
  · rintro ⟨paint,U,sub,budget,mixed⟩
    let G := partialFamily F paint U
    have unif : G.IsUniform 3 := by
      intro T ht
      exact TwoColourCompletion.uniform F u paint T (mem_sdiff.mp ht).1
    have oldEq : base G=F := by
      ext T
      constructor
      · intro ht
        exact (oldMemberPartial F paint U T).mp (mem_filter.mp ht).2
      · intro ht
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,u T ht⟩,(oldMemberPartial F paint U T).mpr ht⟩
    refine ⟨G,unif,safePartial F noClique paint U mixed,bothPartial F paint U,oldEq,?_⟩
    have count := partialCard F paint U sub
    change F.card+(Fintype.card V).choose 2+Fintype.card V≤(partialFamily F paint U).card+d
    omega

#print axioms rootInjective
#print axioms partialCard
#print axioms oldMemberPartial
#print axioms bothPartial
#print axioms safePartial
#print axioms mixedUnused
#print axioms prescribedLossIff
end FleetHelpers.PartialFullStar
