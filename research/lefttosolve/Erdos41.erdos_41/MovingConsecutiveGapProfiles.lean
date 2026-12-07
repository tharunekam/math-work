module
prelude
public import ForwardMovingDip
public import FewGapCubicSeparation
public import CriticalGapConsecutiveStrips

@[expose] public section
namespace Erdos41.MovingConsecutiveGapProfiles
open FullForwardGapCount

/-- A persistent cubic floor for the original physical site count forces two separated
runs of consecutive arguments for the complete positive-difference profile. -/
theorem strips (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (p n : Nat)
    (floor : ∀ H,n≤H → H≤p*(A ∩ Set.Icc 1 H).ncard^3) :
    ∃ L : Nat, 0<L ∧ ∀ s : Nat, n≤s^3 → p≤s^3 → 0<s →
      ∃ a∈A, s^3<a ∧ a≤L*s^3 ∧ ∀ i j : Nat,
        i≤s^3/(128*L+1) → j≤s^3/(128*L+1) →
        (128*L)*(cumulative A (a+s^3-j))^3*(a+i)^2 <
          (128*L-16)*(cumulative A (a+i))^3*(a+s^3-j)^2 := by
  let C := 216*p^2
  let M := 8*(C+1)
  let b := 8*(p+1)
  let k := 2*(b*M)+1
  let L := (b^k)^3
  have posB : 0<b := by dsimp [b]; omega
  have posL : 0<L := Nat.pow_pos (Nat.pow_pos posB)
  refine ⟨L,posL,?_⟩
  intro s late pLate sPos
  let R := s^3
  have rPos : 0<R := Nat.pow_pos sPos
  obtain ⟨a,site,lo,upper,dip⟩ := ForwardMovingDip.dip A B p n floor M s late sPos
  change a ≤ (b^k*s)^3 at upper
  rw [Nat.mul_pow (b^k) s 3] at upper
  have hi : a≤L*R := upper
  have aLate : n≤a := late.trans lo.le
  have pA : p<a := pLate.trans_lt lo
  have pairs := FewSiteGaps.pairs A B a
  rw [Nat.choose_two_right] at pairs
  have lb : a^2≤C*(cumulative A a)^3 := by
    apply Nat.le_of_not_gt
    intro few
    exact (Nat.not_lt_of_ge (floor a aLate)) (FewGapCubicSeparation.small _ _ a p pA pairs few)
  have C1 : C≤(C+1)^3 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have scale : 8^3*C≤M^3 := by
    change 8^3*C ≤ (8*(C+1))^3
    rw [Nat.mul_pow 8 (C+1) 3]
    exact Nat.mul_le_mul_left _ C1
  have slope := RelativeForwardScalar.relative a R (cumulative A a)
    (cumulative A (a+R)-cumulative A a) C 8 M (rPos.trans lo) lb scale dip
  have gp : 0<cumulative A a := by
    apply Nat.pos_of_ne_zero
    intro zero
    simp only [zero,Nat.mul_zero,Nat.not_lt_zero] at slope
  have mono (i j : Nat) (le : i≤j) : cumulative A i ≤ cumulative A j := by
    apply Set.ncard_le_ncard _ ((Set.finite_Icc 1 j).subset Set.inter_subset_right)
    intro x mem
    exact ⟨mem.1,mem.2.1,mem.2.2.trans le⟩
  have drop := DirectedForwardScalar.drop a R (cumulative A a) _ lo.le rPos gp slope
  rw [Nat.add_sub_of_le (mono a (a+R) (Nat.le_add_right a R))] at drop
  refine ⟨a,site,lo,hi,?_⟩
  exact CriticalGapConsecutiveStrips.paired (cumulative A) mono L R a posL rPos lo.le hi drop

end Erdos41.MovingConsecutiveGapProfiles
#print axioms Erdos41.MovingConsecutiveGapProfiles.strips
