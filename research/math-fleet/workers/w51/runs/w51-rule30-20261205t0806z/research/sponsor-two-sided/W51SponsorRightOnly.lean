import W51SponsorSidewaysMass

/-! The combined-population criterion for CQ01 can be checked over just
the 2^h eastern words of length h. The reconstructed western word is
forced. A successful population lower bound persists at later horizons. -/
namespace W51.SponsorRightOnly

open Ruliology.CellularAutomata
open Rule30PeriodTwoSideways (Psi glue)
open Rule30PeriodTwoCoupled (CQ01)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30PeriodTwoWidth13 (enc enc_lt testBit_enc wtH wtH_congr)
open W51.SponsorTwoSidedOrbit (mask)
open W51.SponsorSidewaysMass (pairedMass local_Psi)

theorem mask_congr {x y : Int → Bool} (h : Nat)
    (same : ∀ p, -(h:Int)≤p → p≤h → x p=y p) : mask x h=mask y h := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [mask,testBit_enc]
  by_cases small : i<2*h
  · rw [decide_eq_true small,Bool.true_and,Bool.true_and]
    split
    · exact same _ (by change -(h:Int)≤-((i/2+1:Nat):Int); omega)
        (by change -((i/2+1:Nat):Int)≤h; omega)
    · exact same _ (by change -(h:Int)≤((i/2+1:Nat):Int); omega)
        (by change ((i/2+1:Nat):Int)≤h; omega)
  · simp [small]

theorem same_cost (R S : Nat → Bool) (h : Nat) (right : ∀ j, 1≤j → j≤h → R j=S j) :
    pairedMass R h=pairedMass S h := by
  unfold pairedMass
  congr 1
  apply mask_congr
  intro p west east
  unfold glue
  by_cases neg : p<0
  · rw [ite_eq_left neg,ite_eq_left neg]
    exact local_Psi R S h right _ (by omega) (by omega)
  · rw [ite_eq_right neg,ite_eq_right neg]
    by_cases zero : p=0
    · simp [zero]
    · rw [ite_eq_right zero,ite_eq_right zero]
      exact right _ (by omega) (by omega)

theorem mass_mono (R : Nat → Bool) (h k : Nat) (later : h≤k) : pairedMass R h≤pairedMass R k := by
  let x := glue (Psi R) R
  have low : wtH (2*h) (mask x h)=wtH (2*h) (mask x k) := by
    apply wtH_congr
    intro i inside
    simp [mask,testBit_enc,inside,show i<2*k by omega]
  unfold pairedMass
  change wtH (2*h) (mask x h)≤wtH (2*k) (mask x k)
  rw [low]
  exact W51.FinitePopulation.monotone W51.SponsorTwoSidedPopulation.counts _ _ _ (by omega)

def check (A h : Nat) := (List.range (2^h)).all fun y => decide (A<pairedMass (rowOfNat y) h)

theorem check_spec (A h : Nat) : check A h=true ↔ ∀ R, A<pairedMass R h := by
  simp only [check,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro every R
    let y := enc (fun j => R (j+1)) h
    have same : ∀ i, 1≤i → i≤h → rowOfNat y i=R i := by
      intro i one within
      obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
      change y.testBit j=R (j+1)
      simp [y,testBit_enc,show j<h by omega]
    rw [←same_cost _ _ _ same]
    exact every y (enc_lt _ _)
  · exact fun every y _ => every (rowOfNat y)

theorem persistent {A h k : Nat} (later : h≤k) (ok : check A h=true) : check A k=true :=
  (check_spec _ _).mpr fun R => Nat.lt_of_lt_of_le ((check_spec _ _).mp ok R) (mass_mono R h k later)

theorem cq01_iff_right_word_checks : CQ01 ↔ ∀ A, ∃ h, check A h=true := by
  rw [W51.SponsorSidewaysMass.cq01_iff_uniform_mass]
  constructor
  · intro all A
    obtain ⟨h,good⟩ := all A
    exact ⟨h,(check_spec _ _).mpr good⟩
  · intro all A
    obtain ⟨h,good⟩ := all A
    exact ⟨h,(check_spec _ _).mp good⟩

#print axioms mask_congr
#print axioms same_cost
#print axioms mass_mono
#print axioms check_spec
#print axioms persistent
#print axioms cq01_iff_right_word_checks
end W51.SponsorRightOnly
