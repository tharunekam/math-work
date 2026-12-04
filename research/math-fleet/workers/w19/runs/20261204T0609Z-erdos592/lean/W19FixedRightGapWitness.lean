/- SPDX-License-Identifier: Apache-2.0
Every actual successful trace of a winning fixed inside pair has large physical tables.
If flat schedules are available, the right table has a genuine height-two or -three gap.
-/
import W19FlatFixedReduction
import W19SevenCutCountergraph
import W19FiniteCutLift
namespace W19FixedRightGapWitness
open W19GlobalTurns W19LateBranchRules W19FamilyReduction W19ActualTraceCover W19FixedOrEscaping
  W19AlignedPhysicalTrees W19GapSchedule W19MarkedCuts W19PhysicalRecordTable W19ShapeCodec

theorem sizes (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true) :
    7≤k.1.sum ∧ k.2.sum+1=k.1.sum := by
  have cert : W19FiniteCutLift.Certificates 6 := by
    rintro l r ⟨hl,hr,lo,hi,bal⟩
    exact W19SevenCutCountergraph.certificates l r hl hr (by omega) (by omega)
  have bal := (W19FixedInsideObstruction.obstruction P bad nt f hf floor k win inside).2.1
  refine ⟨?_,bal.symm⟩
  by_contra! low
  have bounded (t : Trace floor) (ok : fixed k P t.label) (_ : W19FiniteCutLift.On t f) :
      t.side=true ∧ t.leftEvents.count .cut≤6 :=
    ⟨inside t ok.1,by rw [←(W19FixedInsideObstruction.fixed_counts t ok).1]; omega⟩
  obtain ⟨a,b,c,l,r,l',r',l'',r'',s,i,j,q⟩ :=
    W19FiniteCutLift.triangle_of_bound cert (fixed k P) (fun h => bad h.1) f hf floor win bounded
  exact nt ⟨a,b,c,l,r,l',r',l'',r'',s,i.1,j.1,q.1⟩

private theorem eq_ones (s : List Height) (h : ∀ a∈s,a=.one) :
    s.map val=List.replicate s.length 1 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ha := h a List.mem_cons_self
    have tail := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [ha,tail,val,List.replicate_succ]

theorem trace (cert : W19FlatFixedReduction.FlatSchedules) (P : Pay V V) (bad : ¬P none)
    (nt : ¬Triangle P) (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true)
    (t : Trace floor) (ok : fixed k P t.label) :
    7≤t.leftEvents.count .cut ∧ 6≤t.rightEvents.count .cut ∧
      ∃ r : Table,Positive r ∧ t.rightEvents.filterMap countEvent=digits r ∧
        (Height.two∈W19SixTableAnalysis.heights r ∨ Height.three∈W19SixTableAnalysis.heights r) := by
  obtain ⟨lo,bal⟩ := sizes P bad nt f hf floor k win inside
  obtain ⟨lc,rc⟩ := W19FixedInsideObstruction.fixed_counts t ok
  have sorted : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨_,a⟩ := t.woven.localNumbers
  obtain ⟨r,rp,hr,count⟩ := W19PhysicalRecordTable.actual t.rightRead (sorted.sublist (a.cons_cons 0))
  refine ⟨by omega,by omega,r,rp,hr,?_⟩
  by_contra! neither
  have ones := eq_ones (W19SixTableAnalysis.heights r) (by
    intro a ha
    cases a with
    | one => rfl
    | two => exact (neither.1 ha).elim
    | three => exact (neither.2 ha).elim)
  have len := W19SixTableAnalysis.lengths r
  have hlen : (W19SixTableAnalysis.heights r).length=k.2.sum-1 := by omega
  have rk : k.2=t.rightEvents.filterMap countEvent := (congrArg Prod.snd ok.2).symm
  apply W19FlatFixedReduction.right_ne_flat cert P bad nt f hf floor k win inside
  rw [←hlen,←ones]
  exact (rk.trans hr).trans (W19SixTableAnalysis.record_of_positive_count r rp (by omega))
end W19FixedRightGapWitness
