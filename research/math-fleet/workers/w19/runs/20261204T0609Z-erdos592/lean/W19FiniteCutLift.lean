/- SPDX-License-Identifier: Apache-2.0 -/
import W19SevenCutCover

namespace W19FiniteCutLift
open W19PhysicalRecordTable W19CertifiedCover W19TableEnumeration W19ActualTraceCover
  W19FamilyReduction W19LateBranchRules W19ShapeCodec W19MarkedCuts W19WeaveTokens
  W19PlainFinish W19CursorTransfer W19ControlShape W19GlobalTurns W19GamePrediction W19RecordedChoice

noncomputable section

/-- The smaller sizes have already been eliminated without additional premises. -/
def Valid (K : ℕ) (l r : Table) : Prop :=
  Positive l ∧ Positive r ∧ 6≤leafCount l ∧ leafCount l≤K ∧ leafCount r+1=leafCount l

def Certificates (K : ℕ) : Prop := ∀ l r : Table, Valid K l r →
  ∃ e : Entry, Checks e=true ∧ e.leftRecord=digits l ∧ e.rightRecord=digits r

private def selected {K : ℕ} (c : Certificates K) (l r : Table) : List Entry := by
  classical
  exact if v : Valid K l r then [(c l r v).choose] else []

private def entries {K : ℕ} (c : Certificates K) : List Entry :=
  (List.range (K+1)).flatMap fun n => (tables n).flatMap fun l =>
    (tables (n-1)).flatMap (selected c l)

private theorem selected_ok {K : ℕ} (c : Certificates K) (l r : Table) :
    ∀ e∈selected c l r,Checks e=true ∧ e.leftRecord=digits l ∧ e.rightRecord=digits r := by
  classical
  intro e he
  by_cases v : Valid K l r
  · simp only [selected,dif_pos v,List.mem_singleton] at he
    exact he ▸ (c l r v).choose_spec
  · simp [selected,v] at he

private theorem checked {K : ℕ} (c : Certificates K) : (entries c).all Checks=true := by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨n,_,hn⟩ := List.mem_flatMap.mp he
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hn
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hl
  exact (selected_ok c l r e hr).1

/-- The record bound contains no choice of a word or thinning. -/
def Small (K : ℕ) (z : Result) : Prop :=
  ∃ l r : Table, Valid K l r ∧ W19SevenCutCover.records l r z

private theorem covered {K : ℕ} (c : Certificates K) {z : Result} (sm : Small K z) :
    ∃ e∈entries c,Covers e z := by
  classical
  obtain ⟨l,r,v,rec⟩ := sm
  obtain ⟨hl,hr,low,high,bal⟩ := v
  let v' : Valid K l r := ⟨hl,hr,low,high,bal⟩
  let e := (c l r v').choose
  have he : e∈selected c l r := by simp [selected,v',e]
  have nl : leafCount l∈List.range (K+1) := List.mem_range.mpr (by omega)
  have lm : l∈tables (leafCount l) := complete hl
  have rm : r∈tables (leafCount l-1) := by
    rw [show leafCount l-1=leafCount r by omega]
    exact complete hr
  refine ⟨e,List.mem_flatMap.mpr ⟨_,nl,List.mem_flatMap.mpr ⟨l,lm,List.mem_flatMap.mpr ⟨r,rm,he⟩⟩⟩,?_⟩
  cases z with
  | none => exact rec.elim
  | some p =>
    have ok := selected_ok c l r e he
    exact ⟨rec.1.trans ok.2.1.symm,rec.2.trans ok.2.2.symm⟩

private theorem small_of_trace {K floor : ℕ} (t : Trace floor) (side : t.side=true)
    (low : 6≤t.leftEvents.count .cut) (high : t.leftEvents.count .cut≤K) : Small K t.label := by
  have sort : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨ll,rr⟩ := t.woven.localNumbers
  obtain ⟨l,hl,x,cx⟩ := actual t.leftRead (sort.sublist (ll.cons_cons 0))
  obtain ⟨r,hr,y,cy⟩ := actual t.rightRead (sort.sublist (rr.cons_cons 0))
  have bal := W19ActualCutBalance.inside t side
  exact ⟨l,r,⟨hl,hr,by omega,by omega,by omega⟩,x,y⟩

def Past (K : ℕ) (P : Pay V V) (z : Result) := W19InsideSixCuts.Large P z ∧ ¬Small K z

theorem cuts {K floor : ℕ} {P : Pay V V} (t : Trace floor) (ok : Past K P t.label)
    (s : t.side=true) : K<t.leftEvents.count .cut ∧ K≤t.rightEvents.count .cut := by
  have low := (W19InsideSixCuts.large_cuts t ok.1 s).1
  have bal := W19ActualCutBalance.inside t s
  have miss : ¬t.leftEvents.count .cut≤K := fun high => ok.2 (small_of_trace t s low high)
  omega

/-- Thinning depends on the finite bound K. The original parameter f is unrestricted. -/
theorem thin {K : ℕ} (c : Certificates K) (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor) :
    ∃ h : ℕ→ℕ, StrictMono h ∧ RootWin (f∘h) (Past K P) floor := by
  obtain ⟨h,hh,w⟩ := W19InsideSixCuts.thin P bad nt f hf floor win
  have nt' : ¬Triangle (W19InsideSixCuts.Large P) := by
    rintro ⟨a,b,d,l,r,l',r',l'',r'',s,i,j,k⟩
    exact nt ⟨a,b,d,l,r,l',r',l'',r'',s,i.1,j.1,k.1⟩
  obtain ⟨j,hj,ww⟩ := W19FiniteAvoidance.avoid (entries c) (checked c) (W19InsideSixCuts.Large P)
    (fun z => bad z.1) nt' (f∘h) (hf.comp hh) floor w
  let p := markCounts (root 2) []
  refine ⟨h∘j,hh.comp hj,LabelledGame.outcomeTrue_mono (increasing (p.interleave p) floor) ?_ _ ww⟩
  intro z ok
  refine ⟨ok.1,?_⟩
  intro sm
  obtain ⟨e,he,hit⟩ := covered c sm
  exact ok.2 e he hit

def On {floor : ℕ} (t : Trace floor) (f : ℕ→ℕ) : Prop :=
  ∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f

/-- Every demanded finite bound has an actual inside trace on the original winning sequence. -/
theorem unbounded (cert : ∀ K,Certificates K) (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor)
    (inside : ∀ t : Trace floor,P t.label → On t f → t.side=true) :
    ∀ K : ℕ, ∃ t : Trace floor,P t.label ∧ On t f ∧ t.side=true ∧
      K<t.leftEvents.count .cut ∧ K≤t.rightEvents.count .cut := by
  intro K
  obtain ⟨h,_,w⟩ := thin (cert K) P bad nt f hf floor win
  obtain ⟨t,ok,clock⟩ := W19SixCutReservoir.witness (Past K P) (fun z => bad z.1.1) (f∘h) floor w
  have onOriginal : On t f := by
    intro v mem
    obtain ⟨i,hi⟩ := clock v mem
    exact ⟨h i,hi⟩
  have s := inside t ok.1.1 onOriginal
  exact ⟨t,ok.1.1,onOriginal,s,cuts t ok s⟩

/-- A uniform bound only on successful physical traces on this particular sequence suffices.
Certificates are required only through the specified bound. -/
theorem triangle_of_bound {K : ℕ} (c : Certificates K) (P : Pay V V) (bad : ¬P none)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor)
    (bounded : ∀ t : Trace floor,P t.label → On t f → t.side=true ∧ t.leftEvents.count .cut≤K) :
    Triangle P := by
  by_contra nt
  obtain ⟨h,_,w⟩ := thin c P bad nt f hf floor win
  obtain ⟨t,ok,clock⟩ := W19SixCutReservoir.witness (Past K P) (fun z => bad z.1.1) (f∘h) floor w
  have original : On t f := by
    intro v mem
    obtain ⟨i,hi⟩ := clock v mem
    exact ⟨h i,hi⟩
  obtain ⟨s,hi⟩ := bounded t ok.1.1 original
  exact (Nat.not_lt_of_ge hi) (cuts t ok s).1

end
end W19FiniteCutLift
