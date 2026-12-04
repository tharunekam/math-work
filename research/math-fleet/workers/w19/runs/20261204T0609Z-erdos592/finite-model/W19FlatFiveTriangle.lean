/- SPDX-License-Identifier: Apache-2.0
Physical five-phase certificates for unbounded ternary X with flat Y.
-/
import W19FlatFiveOwners
import W19PrefixGraft
namespace W19FlatFiveTriangle
open W19AlignedPhysicalTrees W19FlatFiveOwners W19FlatFiveTurns W19ExactChoices W19ExactWord W19GapSchedule
  W19PrefixGraft W19LeafTape W19HeardPivot W19SharedLeafSpan

theorem certificate (p q r s : Part) (tail early : List Height) (w : Height) (X : List ℕ)
    (first : firstView p q r s tail=X) (second : secondView p q r s=X)
    (last : early.map val++[val w,1]=X) : Certified X (List.replicate (X.length-1) 1) := by
  obtain ⟨a,als,af,at'⟩ := aTree p q r s tail
  obtain ⟨b,bls,bf,bt⟩ := bTree early w p.pre.length r.pre.length tail.length
  obtain ⟨c,cls,cf,ct⟩ := cTree early.length q.pre.length s.pre.length
  have blen := congrArg List.length first
  have flen := congrArg List.length second
  have clen := congrArg List.length last
  simp [firstView,secondView,Part.all] at blen flen clen
  have bsize : p.pre.length+r.pre.length+tail.length+3=X.length-1 := by omega
  have csize : q.pre.length+s.pre.length+3=X.length-1 := by omega
  have tsize : early.length+1=X.length-1 := by omega
  refine ⟨a,b,c,W19FlatFiveTurns.schedule early.length p.pre.length q.pre.length r.pre.length s.pre.length,by simpa [first] using af,by simpa [second] using at',
    by simpa [bsize] using bf,by simpa [last] using bt,by simpa [csize] using cf,by simpa [tsize] using ct,?_⟩
  exact ordered _ _ _ _ _ _ _ _ _ _ als bls cls

theorem triangle (g : Family) (p q r s : Part) (tail early : List Height) (w : Height) (X : List ℕ)
    (first : firstView p q r s tail=X) (second : secondView p q r s=X)
    (last : early.map val++[val w,1]=X)
    (hl : g.leftRecord=architectRecord (true,X)) (hr : g.rightRecord=architectRecord (true,List.replicate (X.length-1) 1))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,b,c,ks,aa,ab,ba,bb,ca,cb,o⟩ := certificate p q r s tail early w X first second last
  exact W19GapSchedule.triangle g a b c _ _ _ hl hr aa ab ba bb ca cb o floor win
end W19FlatFiveTriangle
