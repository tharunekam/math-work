import W51SponsorTwoSidedOrbit

/-! Quantitative use of the sponsor's sideways reconstruction. A choice
of right row fixes every left cell needed by a finite alternating cone.
The uniform lower bound on their combined population is equivalent to CQ01. -/
namespace W51.SponsorSidewaysMass

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30PeriodTwoCoupled (altCol CQ01)
open Rule30PeriodTwoSideways (FinConfig glue Psi Psi_inX Psi_free exact_death_center)
open Rule30PeriodTwoWidth13 (wtH wtH_congr)
open W51.SponsorTwoSidedPopulation (cone config counts encode_config)
open W51.SponsorTwoSidedOrbit (mask mask_agrees)

theorem reconstructed (R : Nat → Bool) (t : Nat) : evol (glue (Psi R) R) t 0=altCol t :=
  (Rule30PeriodTwoSideways.evol_glue _ _ (Psi_inX R) (Psi_free R) t 0).trans
    (Rule30PeriodTwoSideways.gluedRun_zero _ _ t)

theorem prefix_iff (L R : Nat → Bool) (h : Nat) :
    (∀ t, t≤h → evol (glue L R) t 0=altCol t) ↔ ∀ i, 1≤i → i≤h → L i=Psi R i := by
  constructor
  · intro ok i
    induction i using Nat.strongRecOn with
    | ind d ih =>
      intro positive inside
      apply Classical.byContradiction
      intro mismatch
      exact (exact_death_center positive (fun i one low => ih i low one (by omega)) mismatch).2 (ok d inside)
  · intro agree t small
    refine (cone _ _ t 0 ?_).trans (reconstructed R t)
    intro p west east
    unfold glue
    by_cases neg : p<0
    · rw [ite_eq_left neg,ite_eq_left neg]
      exact agree _ (by omega) (by omega)
    · rw [ite_eq_right neg,ite_eq_right neg]

theorem local_Psi (R S : Nat → Bool) (h : Nat) (same : ∀ i, 1≤i → i≤h → R i=S i) :
    ∀ i, 1≤i → i≤h → Psi R i=Psi S i := by
  apply (prefix_iff (Psi R) S h).mp
  intro t small
  refine (cone _ _ t 0 ?_).trans (reconstructed R t)
  intro p west east
  unfold glue
  by_cases neg : p<0
  · rw [ite_eq_left neg,ite_eq_left neg]
  · rw [ite_eq_right neg,ite_eq_right neg]
    by_cases zero : p=0
    · simp [zero]
    · rw [ite_eq_right zero,ite_eq_right zero]
      exact (same _ (by omega) (by omega)).symm

def pairedMass (R : Nat → Bool) (h : Nat) := wtH (2*h) (mask (glue (Psi R) R) h)

private theorem cost_config (c : Bool) (y h : Nat) :
    wtH (2*h) (mask (config c y) h)=wtH (2*h) y := by
  apply wtH_congr
  intro i hi
  rcases Nat.mod_two_eq_zero_or_one i with even|odd
  · let d := i/2
    have idx : 2*d=i := by dsimp only [d]; omega
    have near := mask_agrees (config c y) h (.negSucc d)
      (by change -(h:Int)≤-((d+1 : Nat) : Int); omega)
      (by change -((d+1 : Nat) : Int)≤h; omega)
    change (mask (config c y) h).testBit (2*d)=y.testBit (2*d) at near
    simpa only [idx] using near
  · let d := i/2
    have idx : 2*d+1=i := by dsimp only [d]; omega
    have near := mask_agrees (config c y) h (.ofNat (d+1))
      (by change -(h:Int)≤((d+1 : Nat) : Int); omega)
      (by change ((d+1 : Nat) : Int)≤h; omega)
    change (mask (config c y) h).testBit (2*d+1)=y.testBit (2*d+1) at near
    simpa only [idx] using near

private theorem finite_cost (x : Int → Bool) (fin : FinConfig x) :
    ∃ A, ∀ h, wtH (2*h) (mask x h)≤A := by
  obtain ⟨y,eq⟩ := encode_config x fin
  refine ⟨y,fun h => ?_⟩
  calc wtH (2*h) (mask x h) = wtH (2*h) (mask (config (x 0) y) h) := by rw [eq]
       _ = wtH (2*h) y := cost_config _ _ _
       _ ≤ y := W51.FinitePopulation.count_le_seed counts _ _

theorem cq01_iff_uniform_mass : CQ01 ↔ ∀ A, ∃ h, ∀ R, A<pairedMass R h := by
  constructor
  · intro cq A
    obtain ⟨h,empty⟩ := W51.SponsorTwoSidedSearch.cq01_iff_empty_frontiers.mp cq A
    exact ⟨h,fun R => W51.SponsorTwoSidedOrbit.physical_floor altCol A h empty
      (glue (Psi R) R) (fun t _ => reconstructed R t)⟩
  · intro divergence
    apply Rule30PeriodTwoSideways.CQ01_iff_Psi.mpr
    intro R finiteR finiteL
    obtain ⟨A,cap⟩ := finite_cost _ (Rule30PeriodTwoSideways.glue_fin finiteL finiteR)
    obtain ⟨h,over⟩ := divergence A
    exact Nat.not_lt_of_ge (cap h) (over R)

#print axioms reconstructed
#print axioms prefix_iff
#print axioms local_Psi
#print axioms cq01_iff_uniform_mass
end W51.SponsorSidewaysMass
