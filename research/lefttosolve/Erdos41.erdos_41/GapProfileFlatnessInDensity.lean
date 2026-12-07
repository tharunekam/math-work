module
prelude
public import MovingConsecutiveGapProfiles
public import CriticalGapExceptionalSites
public import CofinalZeroRatio

@[expose] public section
namespace Erdos41.GapProfileFlatnessInDensity
open FullForwardGapCount

/-- On arbitrarily late windows of each aspect, a common relative profile band
covers all except at most R/(128L+1) physical arguments. -/
def flat (A : Set Nat) : Prop :=
  ∀ L n : Nat, 0<L → ∃ s≥n, 0<s ∧ ∃ bad : List Nat, bad.length≤s^3/(128*L+1) ∧
    ∀ x z : Nat, s^3≤x → x≤(L+1)*s^3 → s^3≤z → z≤(L+1)*s^3 → x∉bad → z∉bad →
      (128*L-16)*(cumulative A x)^3*z^2 ≤ (128*L)*(cumulative A z)^3*x^2

theorem counts (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (profiles : flat A)
    (p n : Nat) : ∃ H, n≤H ∧ p*(A ∩ Set.Icc 1 H).ncard^3 < H := by
  apply Classical.byContradiction
  intro exclude
  have floor (H : Nat) (late : n≤H) : H≤p*(A ∩ Set.Icc 1 H).ncard^3 :=
    Nat.le_of_not_gt fun tiny => exclude ⟨H,late,tiny⟩
  obtain ⟨L,posL,windows⟩ := MovingConsecutiveGapProfiles.strips A B p n floor
  obtain ⟨s,large,pos,bad,size,close⟩ := profiles L (max n p) posL
  have cubes := Nat.le_self_pow (by decide : 3 ≠ 0) s
  obtain ⟨a,_,lo,hi,sep⟩ := windows s (by omega) (by omega) pos
  have up : a+s^3≤(L+1)*s^3 := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have bound := CriticalGapExceptionalSites.count (cumulative A) (128*L) (s^3) a bad sep
    (fun x z lx hx lz hz => close x z (by omega) (by omega) (by omega) (by omega))
  exact (Nat.not_lt_of_ge size) bound

/-- Sparse exceptions to moving critical-profile flatness force the literal original zero liminf. -/
theorem zero (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A) (profiles : flat A) :
    Filter.atTop.liminf (fun H : Nat => ((A ∩ Set.Icc 1 H).ncard : ℝ)/(H:ℝ)^(1/3:ℝ))=0 := by
  exact CofinalZeroRatio.zero _ (fun p _ n => counts A B profiles p n)

end Erdos41.GapProfileFlatnessInDensity
#print axioms Erdos41.GapProfileFlatnessInDensity.counts
#print axioms Erdos41.GapProfileFlatnessInDensity.zero
