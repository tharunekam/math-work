import GhostPhysicalNesting
import GhostRowCounts

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostOutsideEdge
open WastlundGhostPhysical WastlundGhostSwitch WastlundGhostStatistic WastlundGhostDeletion WastlundGhostEdge

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

theorem cloneUsed (s : Finset (Edge R C)) (hs : Legal s) (c : C) :
    Sum.inr c ∈ range (rows s hs) ↔ (none,c)∈s := by
  constructor
  · rintro ⟨⟨⟨o,d⟩,hd⟩,he⟩
    cases o with
    | none =>
      have e : d=c := Sum.inr.inj he
      exact e ▸ hd
    | some r => cases he
  · intro h
    exact ⟨⟨(none,c),h⟩,rfl⟩

theorem addOutside (s : Finset (Edge R C)) (hs : Legal s) (a : Edge R C)
    (hcol : ∀ e∈s,e.2 ≠ a.2) (hrow : rowId a ∉ range (rows s hs)) : Legal (insert a s) := by
  have oldRow (e : Edge R C) (he : e∈s) : rowId e ∈ range (rows s hs) := ⟨⟨e,he⟩,rfl⟩
  have sameRow (e f : Edge R C) (hn : e.1 ≠ none) (hh : e.1=f.1) : rowId e=rowId f := by
    rcases e with ⟨o,c⟩
    rcases f with ⟨q,d⟩
    change o=q at hh
    subst q
    cases o with
    | none => exact (hn rfl).elim
    | some r => rfl
  constructor
  · intro u v hu hv he
    obtain hu | hu := Finset.mem_insert.mp hu
    · subst u
      obtain h | h := Finset.mem_insert.mp hv
      · exact h.symm
      · exact (hcol v h he.symm).elim
    · obtain h | h := Finset.mem_insert.mp hv
      · subst v
        exact (hcol u hu he).elim
      · exact hs.col hu h he
  · intro u v hu hv hn he
    obtain hu | hu := Finset.mem_insert.mp hu
    · subst u
      obtain h | h := Finset.mem_insert.mp hv
      · exact h.symm
      · exact (hrow ((sameRow a v hn he).symm ▸ oldRow v h)).elim
    · obtain h | h := Finset.mem_insert.mp hv
      · subst v
        exact (hrow ((sameRow u a hn he) ▸ oldRow u hu)).elim
      · exact hs.row hu h hn he

/-- A proposed smaller support plus its eligible outside minimum in the
missing column b gives a cutoff determined entirely by the revealed data. -/
theorem observedCutoff (k : ℕ) (b : C) (p v : Finset (Edge R C)) (hp : p∈small k univ b)
    (a : Edge R C) (hc : a.2=b) (hr : rowId a ∉ range (rows p hp.1.1))
    (w : R → C → ℝ) (x : C → ℝ) (hv : best (family (k+1) univ) w x v) :
    amount w x v ≤ amount w x p + a.1.elim (x b) (fun r=>w r b) := by
  classical
  have avoid (e) (he : e∈p) : e.2 ≠ a.2 := hc ▸ hp.2 e he
  have ha : a∉p := fun h => avoid a h rfl
  have hs : insert a p ∈ family (k+1) univ :=
    ⟨addOutside p hp.1.1 a avoid hr,by simp [ha,hp.1.2.1],fun _ _ => mem_univ _⟩
  have h := hv.2 _ hs
  simpa only [amount, Finset.sum_insert ha,hc,add_comm] using h

theorem outsideColumn (p v : Finset (Edge R C)) (hp : Legal p) (hv : Legal v)
    (nest : range (rows p hp) ⊆ range (rows v hv)) (a : v) (ha : rows v hv a ∉ range (rows p hp)) :
    (none,a.val.2) ∉ p := by
  intro old
  have keep := (cloneUsed v hv _).mp (nest ((cloneUsed p hp _).mpr old))
  have eq := hv.col a.property keep rfl
  apply ha
  change rowId a.val ∈ _
  rw [eq]
  exact (cloneUsed p hp _).mpr old

/-- For nested physical matchings the change in ghost count is exactly the
label of their single additional augmented row. -/
theorem ghostChange (p v : Finset (Edge R C)) (hp : Legal p) (hv : Legal v)
    (card : v.card=p.card+1) (nest : range (rows p hp) ⊆ range (rows v hv)) :
    ∃ a : v, rows v hv a ∉ range (rows p hp) ∧ (none,a.val.2) ∉ p ∧
      (ghostColumns v).card = (ghostColumns p).card + if a.val.1=none then 1 else 0 := by
  classical
  have cc : Fintype.card (↥v)=Fintype.card (↥p)+1 := by simpa using card
  obtain ⟨a,ha,uniq⟩ := WastlundGhostRowCounts.oneNew cc (rows p hp) (rows v hv) nest
  have fresh := outsideColumn p v hp hv nest a ha
  refine ⟨a,ha,fresh,?_⟩
  have old (c : C) (he : (none,c)∈p) : (none,c)∈v :=
    (cloneUsed v hv c).mp (nest ((cloneUsed p hp c).mpr he))
  have new (c : C) (he : (none,c)∈v) (hn : (none,c)∉p) : (none,c)=a.val := by
    let j : v := ⟨(none,c),he⟩
    have outside : rows v hv j ∉ range (rows p hp) := fun h => hn ((cloneUsed p hp c).mp h)
    exact congrArg Subtype.val (uniq j outside)
  by_cases ghost : a.val.1=none
  · have identity : a.val=(none,a.val.2) := Prod.ext ghost rfl
    have sets : ghostColumns v=insert a.val.2 (ghostColumns p) := by
      ext c
      simp only [ghostColumns,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · intro h
        by_cases g : (none,c)∈p
        · exact Or.inr g
        · exact Or.inl (congrArg Prod.snd (new c h g))
      · rintro (hc | h)
        · subst c
          exact identity ▸ a.property
        · exact old _ h
    have nf : a.val.2 ∉ ghostColumns p := by simpa [ghostColumns] using fresh
    rw [sets,Finset.card_insert_of_notMem nf,if_pos ghost]
  · have sets : ghostColumns v=ghostColumns p := by
      ext c
      simp only [ghostColumns,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨fun h => ?_,old c⟩
      by_contra hn
      exact ghost (congrArg Prod.fst (new c h hn)).symm
    simp [sets,ghost]

end WastlundGhostOutsideEdge
