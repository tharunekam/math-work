/- SPDX-License-Identifier: Apache-2.0
Assemble a finite checked list from one existential word for each actual
positive six/five table pair, keeping the previous five-cut table intact.
No certificate is asserted to exist without the explicit premise.
-/
import W19SixCutReservoir
namespace W19SevenCutCover
open W19PhysicalRecordTable W19CertifiedCover W19TableEnumeration W19ActualTraceCover
  W19FamilyReduction W19LateBranchRules W19ShapeCodec W19MarkedCuts W19WeaveTokens
noncomputable section

abbrev Certificates : Prop := ∀ l r : Table,Positive l → Positive r → leafCount l=6 → leafCount r=5 →
  ∃ e : Entry,Checks e=true ∧ e.leftRecord=digits l ∧ e.rightRecord=digits r

private def Valid (l r : Table) := Positive l ∧ Positive r ∧ leafCount l=6 ∧ leafCount r=5

private def selected (c : Certificates) (l r : Table) : List Entry := by
  classical
  exact if v : Valid l r then [(c l r v.1 v.2.1 v.2.2.1 v.2.2.2).choose] else []

private theorem valid_selected (c : Certificates) (l r : Table) :
    ∀ e∈selected c l r,Checks e=true ∧ e.leftRecord=digits l ∧ e.rightRecord=digits r := by
  classical
  intro e he
  by_cases v : Valid l r
  · simp only [selected,dif_pos v,List.mem_singleton] at he
    exact he ▸ (c l r v.1 v.2.1 v.2.2.1 v.2.2.2).choose_spec
  · simp [selected,v] at he

private def extra (c : Certificates) : List Entry :=
  (tables 6).flatMap fun l=>(tables 5).flatMap (selected c l)

def entries (c : Certificates) := W19FiveCutLookup.entries ++ extra c

theorem checked (c : Certificates) : (entries c).all Checks=true := by
  rw [entries,List.all_append,W19FiveCutLookup.checked,Bool.true_and]
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨l,_,r⟩ := List.mem_flatMap.mp he
  obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp r
  exact (valid_selected c l r e mem).1

theorem found (c : Certificates) {l r : Table} (hl : Positive l) (hr : Positive r)
    (lc : leafCount l=6) (rc : leafCount r=5) :
    ∃ e∈entries c,e.leftRecord=digits l ∧ e.rightRecord=digits r := by
  classical
  have v : Valid l r := ⟨hl,hr,lc,rc⟩
  let e := (c l r hl hr lc rc).choose
  have chosen : e∈selected c l r := by simp [selected,v,e]
  have lm : l∈tables 6 := lc ▸ complete hl
  have rm : r∈tables 5 := rc ▸ complete hr
  exact ⟨e,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨l,lm,List.mem_flatMap.mpr ⟨r,rm,chosen⟩⟩),(valid_selected c l r e chosen).2⟩

/-- Record property independent of the certificate choice. -/
def records (l r : Table) : Result→Prop
  | none => False
  | some ((ls,_),(rs,_),_) => ls=digits l ∧ rs=digits r

def Six (z : Result) : Prop :=
  ∃ l r : Table,Positive l ∧ Positive r ∧ leafCount l=6 ∧ leafCount r=5 ∧ records l r z

theorem covered (c : Certificates) {z : Result} (h : Six z) : ∃ e∈entries c,Covers e z := by
  obtain ⟨l,r,hl,hr,lc,rc,num⟩ := h
  obtain ⟨e,mem,x,y⟩ := found c hl hr lc rc
  refine ⟨e,mem,?_⟩
  cases z with
  | none => exact num.elim
  | some p => exact ⟨num.1.trans x.symm,num.2.trans y.symm⟩

theorem of_trace {floor : ℕ} (t : Trace floor) (side : t.side=true) (lc : t.leftEvents.count .cut=6) :
    Six t.label := by
  have sorted : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨ll,rr⟩ := t.woven.localNumbers
  obtain ⟨l,hl,x,cx⟩ := actual t.leftRead (sorted.sublist (ll.cons_cons 0))
  obtain ⟨r,hr,y,cy⟩ := actual t.rightRead (sorted.sublist (rr.cons_cons 0))
  have bal := W19ActualCutBalance.inside t side
  exact ⟨l,r,hl,hr,by omega,by omega,x,y⟩

end
end W19SevenCutCover
