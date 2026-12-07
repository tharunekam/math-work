import FleetHelpers.CliqueSections

namespace FleetHelpers.ApexTransversal
open Finset FleetHelpers.CliqueSections
variable {V : Type*}

def old (T : Finset V) : Finset (Unit ⊕ V) := (∅ : Finset Unit).disjSum T
def apex (T : Finset V) : Finset (Unit ⊕ V) := ({()} : Finset Unit).disjSum T
def attachLink (F L : Finset (Finset V)) [DecidableEq V] :=
  F.image old ∪ L.image apex

private theorem oldInj : Function.Injective (old (V:=V)) := fun _ _ h => by
  simpa only [old,toRight_disjSum] using congrArg Finset.toRight h
private theorem apexInj : Function.Injective (apex (V:=V)) := fun _ _ h => by
  simpa [apex] using congrArg Finset.toRight h
private theorem different (P Q : Finset V) : old P≠apex Q := by
  intro h
  have impossible : (∅ : Finset Unit) = {()} := by
    simpa only [old,apex,toLeft_disjSum] using congrArg Finset.toLeft h
  exact (singleton_ne_empty ()) impossible.symm

variable [DecidableEq V]

@[simp] theorem oldMem (F L : Finset (Finset V)) (T : Finset V) :
    old T∈attachLink F L ↔ T∈F := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨P,hP,eq⟩ := mem_image.mp h
      exact oldInj eq ▸ hP
    · obtain ⟨P,_,eq⟩ := mem_image.mp h
      exact False.elim (different T P eq.symm)
  · intro h
    exact mem_union_left _ (mem_image.mpr ⟨T,h,rfl⟩)

@[simp] theorem apexMem (F L : Finset (Finset V)) (T : Finset V) :
    apex T∈attachLink F L ↔ T∈L := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨P,_,eq⟩ := mem_image.mp h
      exact False.elim (different P T eq)
    · obtain ⟨P,hP,eq⟩ := mem_image.mp h
      exact apexInj eq ▸ hP
  · intro h
    exact mem_union_right _ (mem_image.mpr ⟨T,h,rfl⟩)

theorem cardAttach (F L : Finset (Finset V)) :
    (attachLink F L).card=F.card+L.card := by
  have sep : Disjoint (F.image old) (L.image apex) := by
    apply disjoint_left.mpr
    rintro x hx hy
    obtain ⟨P,_,rfl⟩ := mem_image.mp hx
    obtain ⟨Q,_,eq⟩ := mem_image.mp hy
    exact different P Q eq.symm
  rw [attachLink,card_union_of_disjoint sep,card_image_of_injective _ oldInj,
    card_image_of_injective _ apexInj]

theorem uniform (F L : Finset (Finset V)) (r : Nat) (hF : F.IsUniform (r+1))
    (hL : L.IsUniform r) : (attachLink F L).IsUniform (r+1) := by
  intro E h
  rcases mem_union.mp h with h|h
  · obtain ⟨P,p,rfl⟩ := mem_image.mp h
    simpa [old] using hF P p
  · obtain ⟨P,p,rfl⟩ := mem_image.mp h
    simp [apex,hL P p,Nat.add_comm]

theorem unitCases (S : Finset Unit) : S=∅ ∨ S={()} := by
  by_cases h : ()∈S
  · right
    ext x
    cases x
    simp [h]
  · left
    ext x
    cases x
    simp [h]

theorem emptySections (F L : Finset (Finset V)) (r : Nat) (Q : Finset V) :
    completeSections (attachLink F L) r ∅ Q ↔ Q.powersetCard r⊆F := by
  constructor
  · intro h P hp
    obtain ⟨sp,cp⟩ := mem_powersetCard.mp hp
    apply (oldMem F L P).mp
    exact h ∅ subset_rfl P sp (by simpa using cp)
  · intro h A sub B hb n
    have e : A=∅ := subset_empty.mp sub
    subst A
    apply (oldMem F L B).mpr
    exact h (mem_powersetCard.mpr ⟨hb,by simpa using n⟩)

theorem singleSections (F L : Finset (Finset V)) (r : Nat) (Q : Finset V) :
    completeSections (attachLink F L) (r+1) {()} Q ↔
      Q.powersetCard (r+1)⊆F ∧ Q.powersetCard r⊆L := by
  constructor
  · intro h
    constructor
    · intro P hp
      obtain ⟨sub,n⟩ := mem_powersetCard.mp hp
      exact (oldMem F L P).mp (h ∅ (empty_subset _) P sub (by simpa using n))
    · intro P hp
      obtain ⟨sub,n⟩ := mem_powersetCard.mp hp
      exact (apexMem F L P).mp (h {()} subset_rfl P sub (by simp [n,Nat.add_comm]))
  · rintro ⟨f,l⟩ A _ B sub n
    rcases unitCases A with e|e <;> subst A
    · exact (oldMem F L B).mpr (f (mem_powersetCard.mpr ⟨sub,by simpa using n⟩))
    · apply (apexMem F L B).mpr
      apply l
      exact mem_powersetCard.mpr ⟨sub,by simpa [Nat.add_comm] using n⟩

theorem safeIff (F L : Finset (Finset V)) (r k : Nat) :
    ¬(attachLink F L).ContainsCompleteHypergraph (r+1) (k+1) ↔
      ¬F.ContainsCompleteHypergraph (r+1) (k+1) ∧
      ∀ Q : Finset V,Q.card=k → Q.powersetCard (r+1)⊆F → ¬Q.powersetCard r⊆L := by
  constructor
  · intro safe
    constructor
    · rintro ⟨Q,n,cl⟩
      apply safe
      apply (completeIff _ _ _).mpr
      exact ⟨∅,Q,by simpa using n,(emptySections F L _ Q).mpr cl⟩
    · intro Q n cl hL
      apply safe
      apply (completeIff _ _ _).mpr
      exact ⟨{()},Q,by simp [n,Nat.add_comm],(singleSections F L _ Q).mpr ⟨cl,hL⟩⟩
  · rintro ⟨safe,blocked⟩ full
    obtain ⟨S,Q,n,secs⟩ := (completeIff _ _ _).mp full
    rcases unitCases S with e|e <;> subst S
    · exact safe ⟨Q,by simpa using n,(emptySections F L _ Q).mp secs⟩
    · obtain ⟨cl,l⟩ := (singleSections F L _ Q).mp secs
      exact blocked Q (by simpa [Nat.add_comm] using n) cl l

end FleetHelpers.ApexTransversal


namespace FleetHelpers.ApexTransversal
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def ground (r : Nat) : Finset (Finset V) := (univ : Finset V).powersetCard r

def hitsCliques (F D : Finset (Finset V)) (r k : Nat) :=
  ∀ Q : Finset V,Q.card=k → Q.powersetCard (r+1)⊆F →
    ∃ P∈Q.powersetCard r,P∈D

theorem complementary (F D : Finset (Finset V)) (r k : Nat)
    (safe : ¬F.ContainsCompleteHypergraph (r+1) (k+1)) :
    ¬(attachLink F (ground r\D)).ContainsCompleteHypergraph (r+1) (k+1) ↔
      hitsCliques F D r k := by
  rw [safeIff]
  constructor
  · rintro ⟨_,h⟩ Q n f
    by_contra! no
    apply h Q n f
    intro P hp
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hp).2⟩,no P hp⟩
  · intro hit
    refine ⟨safe,?_⟩
    intro Q n f covered
    obtain ⟨P,hp,hd⟩ := hit Q n f
    exact (mem_sdiff.mp (covered hp)).2 hd

def budget (F : Finset (Finset V)) (r k c : Nat) :=
  ∃ D⊆ground r,D.card=c ∧ hitsCliques F D r k

omit [DecidableEq V] in
theorem someBudget (F : Finset (Finset V)) (r k : Nat) (rk : r≤k) :
    ∃ c,budget F r k c := by
  refine ⟨(ground (V:=V) r).card,ground r,subset_rfl,rfl,?_⟩
  intro Q nq _
  obtain ⟨P,sub,sz⟩ := exists_subset_card_eq (show r≤Q.card by omega)
  exact ⟨P,mem_powersetCard.mpr ⟨sub,sz⟩,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩

noncomputable def deficit (F : Finset (Finset V)) (r k : Nat) (rk : r≤k) : Nat := by
  classical
  exact Nat.find (someBudget F r k rk)

omit [DecidableEq V] in
theorem minBudget (F : Finset (Finset V)) (r k : Nat) (rk : r≤k) :
    budget F r k (deficit F r k rk) := by
  classical
  exact Nat.find_spec (someBudget F r k rk)

omit [DecidableEq V] in
theorem minLe (F : Finset (Finset V)) (r k : Nat) (rk : r≤k) (c : Nat)
    (hc : budget F r k c) : deficit F r k rk≤c := by
  classical
  exact Nat.find_min' (someBudget F r k rk) hc

theorem sharpUpper (F L : Finset (Finset V)) (r k : Nat) (rk : r≤k)
    (unif : L.IsUniform r) (safe : ¬(attachLink F L).ContainsCompleteHypergraph (r+1) (k+1)) :
    (attachLink F L).card+deficit F r k rk≤F.card+(Fintype.card V).choose r := by
  classical
  let U := ground (V:=V) r
  have sub : L⊆U := fun T ht => mem_powersetCard.mpr ⟨subset_univ _,unif T ht⟩
  have comp : U\(U\L)=L := by
    ext T
    by_cases h : T∈L
    · simp [h,sub h]
    · simp [h]
  have f := ((safeIff F L r k).mp safe).1
  have witness : hitsCliques F (U\L) r k :=
    (complementary F (U\L) r k f).mp (by change ¬(attachLink F (U\(U\L))).ContainsCompleteHypergraph _ _; rw [comp]; exact safe)
  have bound := minLe F r k rk (U\L).card ⟨U\L,sdiff_subset,rfl,witness⟩
  have counted := card_sdiff_of_subset sub
  have uSize : U.card=(Fintype.card V).choose r := by simp [U,ground]
  have inc := card_le_card sub
  rw [cardAttach]
  omega

theorem sharpAttainment (F : Finset (Finset V)) (r k : Nat) (rk : r≤k)
    (u : F.IsUniform (r+1)) (safe : ¬F.ContainsCompleteHypergraph (r+1) (k+1)) :
    ∃ L : Finset (Finset V), L.IsUniform r ∧ (attachLink F L).IsUniform (r+1) ∧
      ¬(attachLink F L).ContainsCompleteHypergraph (r+1) (k+1) ∧
      (attachLink F L).card+deficit F r k rk=F.card+(Fintype.card V).choose r := by
  classical
  obtain ⟨D,sub,size,hit⟩ := minBudget F r k rk
  let L := ground (V:=V) r\D
  have ul : L.IsUniform r := fun T ht => (mem_powersetCard.mp (mem_sdiff.mp ht).1).2
  refine ⟨L,ul,uniform F L r u ul,(complementary F D r k safe).mpr hit,?_⟩
  have counted : L.card=(ground (V:=V) r).card-D.card := card_sdiff_of_subset sub
  have cap : (ground (V:=V) r).card=(Fintype.card V).choose r := by simp [ground]
  have inc := card_le_card sub
  rw [cardAttach]
  omega

end FleetHelpers.ApexTransversal
