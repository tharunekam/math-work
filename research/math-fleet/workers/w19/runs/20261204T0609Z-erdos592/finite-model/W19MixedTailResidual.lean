/- SPDX-License-Identifier: Apache-2.0 -/
import W19MixedSharedTail
namespace W19MixedTailResidual
open W19MixedSharedTail W19AlignedPhysicalTrees W19AnalyticCover
open private Pivot Pivot.mk pivots test fits above from W19AnalyticCover

private theorem lowFits {S : List Height} (hi : Height.three∈S) {h : Height} (low : h≠.three) :
    fits S h=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have le := of_decide_eq_true (List.all_eq_true.mp yes .three hi)
  cases h <;> simp_all [val]

private theorem lowTest (u w : Height) (xs before p q s r : List Height) (h : Height)
    (low : h≠.three) (inX : Height.three∈xs) (inB : Height.three∈before) :
    test u w xs before (Pivot.mk p q h s r)=false := by
  simp [test,lowFits inX low,lowFits inB low,lowFits (List.mem_cons_of_mem u inX) low]

private theorem residual (u : Height) (xs before : List Height) (inX : Height.three∈xs)
    (inB : Height.three∈before) (P p q : List Height) (low : Height.three∉P) :
    (pivots p q (P++leftTail) (P++rightTail)).any (test u .one xs before)=false := by
  induction P generalizing p q with
  | nil =>
    have one p q s r := lowTest u .one xs before p q s r .one (by decide) inX inB
    have two p q s r := lowTest u .one xs before p q s r .two (by decide) inX inB
    simp only [leftTail,rightTail,List.nil_append,pivots,List.any_cons,List.any_nil,one,two,
      Bool.false_or,Bool.or_false]
    simp [test,fits,above,val]
  | cons h P ih =>
    have sm : h≠Height.three := by intro e;exact low (e ▸ List.mem_cons_self)
    have rest : Height.three∉P := fun mem => low (List.mem_cons_of_mem _ mem)
    change (test u .one xs before (Pivot.mk p q h (P++leftTail) (h::(P++rightTail))) ||
      (pivots (p++[h]) (q++[h]) (P++leftTail) (P++rightTail)).any (test u .one xs before))=false
    rw [lowTest u .one xs before _ _ _ _ _ sm inX inB,ih _ _ rest]
    rfl

/-- The four old analytic host tests reject every member whose common
prefix uses only heights one and two, even with arbitrarily many twos. -/
theorem outside (P : List Height) (low : Height.three∉P) :
    recognizes (P++leftTail) (P++rightTail)=false := by
  cases P with
  | nil => rfl
  | cons h P =>
    have endEq : (h::P)++leftTail=((h::P)++[.one,.two,.three,.two])++[.one] := by
      simp [leftTail,List.append_assoc]
    have last : ((h::P)++leftTail).getLastD .one=.one := by rw [endEq,List.getLastD_concat]
    have pref : ((h::P)++leftTail).dropLast=(h::P)++[.one,.two,.three,.two] := by
      rw [endEq,List.dropLast_concat]
    change (pivots [] [] ((h::P)++leftTail) ((h::P)++rightTail)).any
      (test h (((h::P)++leftTail).getLastD .one) (P++leftTail) (((h::P)++leftTail).dropLast))=false
    rw [last,pref]
    exact residual h _ _ (by simp [leftTail]) (by simp) (h::P) [] [] low

open W19GlobalTurns W19LateBranchRules W19FamilyReduction W19ActualTraceCover W19FixedOrEscaping
  W19MarkedCuts W19SixTableAnalysis W19PhysicalRecordTable

/-- The exclusion and the earlier cut bounds hold simultaneously on one
actual trace of the original fixed inside win, on its original reservoir. -/
theorem witness (P : Pay V V) (bad : ¬P none) (nt : ¬Triangle P)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) (k : W19FixedOrEscaping.Key)
    (win : RootWin f (fixed k P) floor) (inside : ∀ t : Trace floor,P t.label → t.side=true) :
    ∃ (t : Trace floor) (l r : Table),P t.label ∧ record t.label=k ∧ t.side=true ∧
      (∀ v∈t.allEvents.filterMap Event.number,v∈Set.range f) ∧
      W19FixedTraceDichotomy.Physical t l r ∧ W19FixedTraceDichotomy.Alternatives (heights l) (heights r) ∧
      ∀ Q : List Height,¬(heights l=Q++leftTail ∧ heights r=Q++rightTail) := by
  obtain ⟨t,l,r,ok,rec,side,on,phy,alt⟩ := W19FixedTraceDichotomy.witness P bad nt f hf floor k win inside
  exact ⟨t,l,r,ok,rec,side,on,phy,alt,fun Q =>
    W19MixedSharedTail.excludes P bad nt f hf floor k win t ⟨ok,rec⟩ l r phy Q⟩

end W19MixedTailResidual
