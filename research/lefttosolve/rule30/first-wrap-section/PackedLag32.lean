prelude
import PackedLag32Page64

namespace Rule30PackedLag32
open Rule30PackedShoot (layers next)
open Rule30AlignedSection (impossible)


theorem obstruction : impossible 71 32 := Rule30PackedShoot.empty_implies_impossible 32 71 layer71

theorem no_pair (x : Nat→Int→Bool) (ux : Rule30PairSeparation.RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (m : Nat) (age : 71≤m+1)
    (a : Rule30PairedRecords.Agrees x (m+1)) : ¬Rule30PairedRecords.Agrees x (m+32+1) := by
  intro b
  obtain ⟨v,hv,w⟩:=Rule30DiagonalReturn.return_section x ux seed m 32 71 age a b
  obtain ⟨i,hi,c⟩:=obstruction v hv
  exact Bool.noConfusion (c.symm.trans (w i hi))

end Rule30PackedLag32
#print axioms Rule30PackedLag32.obstruction
#print axioms Rule30PackedLag32.no_pair
