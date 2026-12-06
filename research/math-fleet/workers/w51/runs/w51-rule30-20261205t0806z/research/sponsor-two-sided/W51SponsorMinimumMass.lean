import W51SponsorRightOnly

/-! The optimal exterior population for an alternating center is a
nondecreasing integer function with jumps of at most one. When one new
eastern bit is chosen white, the forced western bit costs at most one. -/
namespace W51.SponsorMinimumMass

open Ruliology.CellularAutomata
open Rule30PeriodTwoCoupled (CQ01)
open Rule30PeriodTwoSideways (Psi glue)
open Rule30PeriodTwoWidth13 (enc enc_lt testBit_enc wtH wtH_congr)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open W51.SponsorTwoSidedPopulation (counts)
open W51.SponsorTwoSidedOrbit (mask)
open W51.SponsorSidewaysMass (pairedMass)
open W51.SponsorRightOnly (same_cost mass_mono)

theorem increment (R : Nat → Bool) (h : Nat) : pairedMass R (h+1)=
    pairedMass R h+(Psi R (h+1)).toNat+(R (h+1)).toNat := by
  let x := glue (Psi R) R
  let z := mask x (h+1)
  have low : wtH (2*h) z=wtH (2*h) (mask x h) := by
    apply wtH_congr
    intro i small
    simp [z,mask,testBit_enc,small,show i<2*(h+1) by omega]
  have west : z.testBit (2*h)=Psi R (h+1) := by
    have w := W51.SponsorTwoSidedOrbit.mask_agrees x (h+1) (.negSucc h)
      (by change -((h+1:Nat):Int)≤-((h+1:Nat):Int); omega)
      (by change -((h+1:Nat):Int)≤((h+1:Nat):Int); omega)
    change z.testBit (2*h)=x (.negSucc h) at w
    exact w.trans (by simp [x,glue])
  have east : z.testBit (2*h+1)=R (h+1) := by
    have w := W51.SponsorTwoSidedOrbit.mask_agrees x (h+1) (.ofNat (h+1))
      (by change -((h+1:Nat):Int)≤((h+1:Nat):Int); omega)
      (by change ((h+1:Nat):Int)≤((h+1:Nat):Int); omega)
    change z.testBit (2*h+1)=x (.ofNat (h+1)) at w
    apply w.trans
    unfold x glue
    split
    · rename_i bad
      change ((h+1:Nat):Int)<0 at bad
      omega
    · split
      · rename_i bad
        change ((h+1:Nat):Int)=0 at bad
        omega
      · rfl
  change wtH (2*(h+1)) z=_
  rw [show 2*(h+1)=2*h+1+1 by omega,counts.succ z (2*h+1),counts.succ z (2*h),
    low,west,east]
  rfl

def champion (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if f (n+1)<f (champion f n) then n+1 else champion f n

private theorem wins (f : Nat → Nat) (n i : Nat) (inside : i≤n) : f (champion f n)≤f i := by
  induction n with
  | zero =>
    have eq : i=0 := by omega
    subst i; exact Nat.le_refl _
  | succ n ih =>
    rw [champion]
    split
    · rename_i better
      by_cases last : i=n+1
      · subst i; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt better) (ih (by omega))
    · rename_i previous
      by_cases last : i=n+1
      · rw [last]; omega
      · exact ih (by omega)

def best (h : Nat) := rowOfNat (champion (fun y => pairedMass (rowOfNat y) h) (2^h-1))
def minimum (h : Nat) := pairedMass (best h) h

theorem optimal (h : Nat) (R : Nat → Bool) : minimum h≤pairedMass R h := by
  let y := enc (fun i => R (i+1)) h
  have small : y<2^h := enc_lt _ _
  have same (j : Nat) (one : 1≤j) (le : j≤h) : rowOfNat y j=R j := by
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    change y.testBit i=R (i+1)
    simp [y,testBit_enc,show i<h by omega]
  rw [←same_cost _ _ _ same]
  exact wins (fun z => pairedMass (rowOfNat z) h) (2^h-1) y (by omega)

theorem step (h : Nat) : minimum h≤minimum (h+1) ∧ minimum (h+1)≤minimum h+1 := by
  refine ⟨Nat.le_trans (optimal h (best (h+1))) (mass_mono _ h (h+1) (by omega)),?_⟩
  let S := fun j => if j=h+1 then false else best h j
  have same : pairedMass S h=minimum h := same_cost S (best h) h (fun j _ le => by
    simp [S,show j≠h+1 by omega])
  have off : S (h+1)=false := by simp [S]
  have bound := optimal (h+1) S
  rw [increment,same,off] at bound
  cases bit : Psi S (h+1) <;> simp [bit] at bound <;> omega

theorem hits {A h : Nat} (large : A≤minimum h) : ∃ k, k≤h ∧ minimum k=A := by
  induction h with
  | zero =>
    have eq : minimum 0=0 := rfl
    exact ⟨0,Nat.le_refl _,by omega⟩
  | succ h ih =>
    by_cases old : A≤minimum h
    · obtain ⟨k,le,hit⟩ := ih old
      exact ⟨k,by omega,hit⟩
    · have jump := (step h).2
      exact ⟨h+1,Nat.le_refl _,by omega⟩

theorem cq01_iff_hits_every_population : CQ01 ↔ ∀ A, ∃ h, minimum h=A := by
  rw [W51.SponsorSidewaysMass.cq01_iff_uniform_mass]
  constructor
  · intro all A
    obtain ⟨h,large⟩ := all A
    obtain ⟨k,_,hit⟩ := hits (A:=A) (h:=h) (Nat.le_of_lt (large (best h)))
    exact ⟨k,hit⟩
  · intro all A
    obtain ⟨h,hit⟩ := all (A+1)
    refine ⟨h,fun R => ?_⟩
    have lower := optimal h R
    omega

#print axioms increment
#print axioms optimal
#print axioms step
#print axioms hits
#print axioms cq01_iff_hits_every_population
end W51.SponsorMinimumMass
