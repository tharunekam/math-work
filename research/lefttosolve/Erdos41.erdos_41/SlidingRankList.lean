module
prelude
public import ManyGapRanks

@[expose] public section
namespace Erdos41.SlidingRankList
open ManyGapRanks StretchPartition

def test (f : Nat → Nat) (K m j : Nat) := decide (K*m^2<f (j+1)-f j)
def ranks (f : Nat → Nat) (K m b : Nat) := hits (test f K m) b m

theorem complete (f : Nat → Nat) (K m b : Nat) : (ranks f K m b).Nodup ∧
    (ranks f K m b).length=badCount (test f K m) b m ∧
    ∀j,j∈ranks f K m b ↔ b≤j ∧ j<b+m ∧ K*m^2<f (j+1)-f j := by
  refine ⟨hits_nodup _ _ _,hits_length _ _ _,fun j => ?_⟩
  rw [ranks,hits_mem]
  simp only [test,decide_eq_true_eq]

end Erdos41.SlidingRankList
#print axioms Erdos41.SlidingRankList.complete
