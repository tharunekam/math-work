/- SPDX-License-Identifier: Apache-2.0
Classify the two physical gap words on a single original winning trace
of the fixed, triangle-free, inside height-three game.
-/
import W19NonflatRightWin
import W19FlatTwoBarrier
namespace W19FixedTraceDichotomy
open W19GlobalTurns W19LateBranchRules W19FamilyReduction W19ActualTraceCover W19FixedOrEscaping
  W19AlignedPhysicalTrees W19GapSchedule W19MarkedCuts W19PhysicalRecordTable W19ShapeCodec
  W19ExactChoices W19SixTableAnalysis

/-- The constant case requires a first two before the first three. -/
def Alternatives (X Y : List Height) : Prop :=
  (∃ a∈Y,∃ b∈Y,a≠b) ∨ (Y=List.replicate Y.length Height.two ∧
    ∃ L M S : List Height,X=.one::(L++ .two::(M++ .three::S)) ∧
      (∀ h∈L,h=.one) ∧ .three∉M)

/-- Both tables describe the actual reads of the named trace. -/
structure Physical {floor : ℕ} (t : Trace floor) (l r : Table) : Prop where
  leftPositive : Positive l
  rightPositive : Positive r
  leftDigits : t.leftEvents.filterMap countEvent=digits l
  rightDigits : t.rightEvents.filterMap countEvent=digits r
  leftCuts : t.leftEvents.count .cut=leafCount l
  rightCuts : t.rightEvents.count .cut=leafCount r
  minimumLeft : 7≤t.leftEvents.count .cut
  minimumRight : 6≤t.rightEvents.count .cut
  balance : t.leftEvents.count .cut=t.rightEvents.count .cut+1

private theorem classify (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true)
    (u : Height) (xs Y : List Height) (size : xs.length=Y.length) (mass : Y.length=k.2.sum-1)
    (nonempty : Y≠[]) (hl : k.1=architectRecord (true,(u::xs).map val))
    (hr : k.2=architectRecord (true,Y.map val)) : Alternatives (u::xs) Y := by
  by_cases mixed : ∃ a∈Y,∃ b∈Y,a≠b
  · exact Or.inl mixed
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil Y nonempty
  have flat : Y=List.replicate Y.length v :=
    List.eq_replicate_of_mem (fun t ht => by by_contra other;exact mixed ⟨t,ht,v,hv,other⟩)
  have records : k.2=architectRecord (true,List.replicate xs.length (val v)) := by
    rw [←size] at flat
    simpa only [flat,List.map_replicate] using hr
  let g : Family := ⟨f,hf,k.1,k.2,fixed k P,fun e => bad e.1,
    fun _ _ _ _ _ e => ⟨congrArg Prod.fst e.2,congrArg Prod.snd e.2⟩⟩
  have avoid : ¬ W19ExactWord.ExactTriangle g := by
    rintro ⟨a,b,c,s,ab,ac,bc⟩
    exact nt ⟨a,b,c,_,_,_,_,_,_,s,ab.1,ac.1,bc.1⟩
  cases v with
  | one =>
    apply False.elim
    apply (W19NonflatRightWin.fixed P bad nt f hf floor k win inside).1
    simpa only [size,mass,val] using records
  | three =>
    apply (avoid (W19MaximumBarrier.flatThree g u xs hl _ floor win)).elim
    simpa only [List.map_replicate] using records
  | two =>
    obtain ⟨rfl,L,M,S,eq,ones,no3⟩ := W19FlatTwoBarrier.necessary g u xs hl records floor win avoid
    exact Or.inr ⟨flat,L,M,S,congrArg (List.cons .one) eq,ones,no3⟩

theorem trace (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true)
    (t : Trace floor) (ok : fixed k P t.label) :
    ∃ l r : Table,Physical t l r ∧ Alternatives (heights l) (heights r) := by
  obtain ⟨lo,bal⟩ := W19FixedRightGapWitness.sizes P bad nt f hf floor k win inside
  obtain ⟨lc,rc⟩ := W19FixedInsideObstruction.fixed_counts t ok
  have sorted : (0::t.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp t.sorted).1 a ha),
      (List.pairwise_cons.mp t.sorted).2⟩
  obtain ⟨a,b⟩ := t.woven.localNumbers
  obtain ⟨l,lp,ld,ll⟩ := W19PhysicalRecordTable.actual t.leftRead (sorted.sublist (a.cons_cons 0))
  obtain ⟨r,rp,rd,rr⟩ := W19PhysicalRecordTable.actual t.rightRead (sorted.sublist (b.cons_cons 0))
  refine ⟨l,r,⟨lp,rp,ld,rd,ll,rr,by omega,by omega,by omega⟩,?_⟩
  have lk : k.1=t.leftEvents.filterMap countEvent := (congrArg Prod.fst ok.2).symm
  have rk : k.2=t.rightEvents.filterMap countEvent := (congrArg Prod.snd ok.2).symm
  have leftEq := (lk.trans ld).trans (record_of_positive_count l lp (by omega))
  have rightEq := (rk.trans rd).trans (record_of_positive_count r rp (by omega))
  have lenL := lengths l
  have lenR := lengths r
  have non : heights r≠[] := by intro e;rw [e] at lenR;simp at lenR;omega
  cases e : heights l with
  | nil => rw [e] at lenL;simp at lenL;omega
  | cons u xs =>
    rw [e] at leftEq lenL
    simp only [List.length_cons] at lenL
    exact classify P bad nt f hf floor k win inside u xs (heights r) (by omega) (by omega) non leftEq rightEq

/-- The witness stays on the original winning sequence. Both actual reads,
their cut counts, and the profile alternative refer to the same trace. -/
theorem witness (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true) :
    ∃ (t : Trace floor) (l r : Table),P t.label ∧ record t.label=k ∧ t.side=true ∧
      (∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f) ∧
      Physical t l r ∧ Alternatives (heights l) (heights r) := by
  obtain ⟨t,ok,seq⟩ := W19SixCutReservoir.witness (fixed k P) (fun e => bad e.1) f floor win
  obtain ⟨l,r,physical,alt⟩ := trace P bad nt f hf floor k win inside t ok
  exact ⟨t,l,r,ok.1,ok.2,inside t ok.1,seq,physical,alt⟩
end W19FixedTraceDichotomy
