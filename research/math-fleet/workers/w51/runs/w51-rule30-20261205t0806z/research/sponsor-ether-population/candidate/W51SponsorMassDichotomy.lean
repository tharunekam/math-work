import W51SponsorMinimumMass
import W51SponsorFixedBudget
import W51FiniteConeReconstruction

/-! At fixed population, successful finite light cones yield a single
finite counterexample. If optimal costs are bounded, their stabilized
value is attained by one genuinely finite initial configuration forever. -/
namespace W51.SponsorMassDichotomy

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30PeriodTwoCoupled (altCol CQ01)
open Rule30PeriodTwoSideways (Psi glue)
open Rule30PeriodTwoWidth13 (wtH wtH_le_total wtH_mod testBit_enc)
open W51.SponsorTwoSidedPopulation (config Pass)
open W51.SponsorTwoSidedOrbit (mask)
open W51.SponsorSidewaysMass (pairedMass reconstructed)
open W51.SponsorMinimumMass (minimum best optimal step)

theorem reencode (c : Bool) (y h : Nat) : mask (config c y) h=y%2^(2*h) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mask,testBit_enc,Nat.testBit_mod_two_pow]
  congr 1
  split
  · rename_i even
    change y.testBit (2*(i/2))=y.testBit i
    rw [show 2*(i/2)=i by omega]
  · rename_i odd
    change y.testBit (2*(i/2)+1)=y.testBit i
    rw [show 2*(i/2)+1=i by omega]

theorem optimal_for_any_cone (y h : Nat) (pass : Pass altCol y h) : minimum h≤wtH (2*h) y := by
  let x := config true y
  let R := fun n : Nat => x (n:Int)
  let canonical := glue (Psi R) R
  have right (p : Int) (nonneg : 0≤p) (_inside : p≤h) : x p=canonical p := by
    unfold canonical glue
    rw [ite_eq_right (show ¬p<0 by omega)]
    by_cases zero : p=0
    · subst p; rfl
    · rw [ite_eq_right zero]
      change x p=x (p.toNat:Int)
      rw [show (p.toNat:Int)=p by omega]
  have sameTrace (t : Nat) (inside : t≤h) : evol x t 0=evol canonical t 0 :=
    (pass t inside).trans (reconstructed R t).symm
  have equal := W51.SponsorRightOnly.mask_congr h (W51.FiniteConeReconstruction.recover x canonical h right sameTrace)
  have cost := optimal h R
  change minimum h≤wtH (2*h) (mask canonical h) at cost
  rw [←equal,show x=config true y from rfl,reencode,wtH_mod] at cost
  exact cost

theorem bounded_iff_finite_witness (M : Nat) :
    (∀ h, minimum h≤M) ↔ ∃ y, wtH y y≤M ∧ ∀ t, evol (config true y) t 0=altCol t := by
  constructor
  · intro bounded
    apply (W51.SponsorFixedBudget.survives_iff altCol M).mp
    intro h empty
    have high := W51.SponsorTwoSidedOrbit.physical_floor altCol M h empty
      (glue (Psi (best h)) (best h)) (fun t _ => reconstructed (best h) t)
    exact Nat.not_lt_of_ge (bounded h) high
  · rintro ⟨y,weight,all⟩ h
    exact Nat.le_trans (optimal_for_any_cone y h (fun _ _ => all _)) (Nat.le_trans (wtH_le_total y h) weight)

private theorem peak_exists (M : Nat) (capped : ∀ h, minimum h≤M) :
    ∃ A H, minimum H=A ∧ ∀ h, minimum h≤A := by
  induction M with
  | zero => exact ⟨0,0,rfl,capped⟩
  | succ M ih =>
    by_cases top : ∃ h, minimum h=M+1
    · obtain ⟨H,hit⟩ := top
      exact ⟨M+1,H,hit,capped⟩
    · refine ih fun h => ?_
      have upper := capped h
      have strict : minimum h≠M+1 := fun eq => top ⟨h,eq⟩
      omega

private theorem order {i j : Nat} (le : i≤j) : minimum i≤minimum j := by
  induction j with
  | zero => have same : i=0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases last : i=j+1
    · subst i; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (step _).1

theorem bounded_plateau (M : Nat) (capped : ∀ h, minimum h≤M) :
    ∃ A H y, A≤M ∧ wtH y y=A ∧ (∀ h, H≤h → minimum h=A) ∧
      ∀ t, evol (config true y) t 0=altCol t := by
  obtain ⟨A,H,hit,upper⟩ := peak_exists M capped
  obtain ⟨y,pop,all⟩ := (bounded_iff_finite_witness A).mp upper
  have attained := optimal_for_any_cone y H (fun t _ => all t)
  have ceil := wtH_le_total y H
  refine ⟨A,H,y,by have := capped H; omega,by omega,fun h late => ?_,all⟩
  have lo := order late
  have hi := upper h
  omega

theorem alternative : CQ01 ∨ ∃ A H y, wtH y y=A ∧ (∀ h, H≤h → minimum h=A) ∧
    ∀ t, evol (config true y) t 0=altCol t := by
  by_cases diverges : CQ01
  · exact Or.inl diverges
  · right
    have bounded : ∃ M, ∀ h, minimum h≤M := by
      apply Classical.byContradiction
      intro no
      apply diverges
      apply W51.SponsorMinimumMass.cq01_iff_hits_every_population.mpr
      intro A
      have large : ∃ h, A≤minimum h := by
        apply Classical.byContradiction
        intro none
        exact no ⟨A,fun h => Nat.le_of_lt (Nat.lt_of_not_ge (fun hi => none ⟨h,hi⟩))⟩
      obtain ⟨h,hi⟩ := large
      obtain ⟨k,_,hit⟩ := W51.SponsorMinimumMass.hits hi
      exact ⟨k,hit⟩
    obtain ⟨M,cap⟩ := bounded
    obtain ⟨A,H,y,_,mass,steady,all⟩ := bounded_plateau M cap
    exact ⟨A,H,y,mass,steady,all⟩

#print axioms reencode
#print axioms optimal_for_any_cone
#print axioms bounded_iff_finite_witness
#print axioms bounded_plateau
#print axioms alternative
end W51.SponsorMassDichotomy
