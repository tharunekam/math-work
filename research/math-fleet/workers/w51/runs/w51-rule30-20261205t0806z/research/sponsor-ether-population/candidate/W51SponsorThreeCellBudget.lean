import W51SponsorThreeCellClassification

/-! Exact all-horizon population threshold in the phase-one ether slice.
The initial left row is only prescribed through distance ten and must be
finitely supported. The three allowed eastern black sites may occur anywhere.
At every horizon h ≥ 10 the stated total exterior budget is necessary and
sufficient for a finite alternating initialPrefix; it grows without bound. -/
namespace W51.SponsorThreeCellBudget

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30ZeroBoundary (FinSupp)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30PeriodTwoWidth13 (wtH)
open Rule30PeriodTwoSideways (Psi glue)
open Rule30PeriodTwoCoupled (altCol etherLeft)
open W51.SponsorSidewaysMass (prefix_iff)
open W51.SponsorEtherCost (pop west_count)
open W51.SponsorEtherOptimum (west112)
open W51.SponsorThreeCellClassification (west176 classify)

def Feasible (M h : Nat) : Prop := ∃ (L : Nat → Bool) (z : Nat), FinSupp L ∧
    wtH z z≤3 ∧ (∀ k, pop L k+wtH z z≤M) ∧
    (∀ j, 1≤j → j≤10 → L j=etherLeft 1 j) ∧
    ∀ t, t≤h → evol (glue L (rowOfNat z)) t 0=altCol t

private theorem pop_agrees {L S : Nat → Bool} (h : Nat)
    (same : ∀ j, 1≤j → j≤h → L j=S j) : pop L h=pop S h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [pop,pop,ih (fun j one le => same j one (by omega)),same _ (by omega) (by omega)]

private theorem pop_mono (L : Nat → Bool) (a b : Nat) (le : a≤b) : pop L a≤pop L b := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases last : a=b+1
    · subst a; exact Nat.le_refl _
    · have old := ih (by omega)
      rw [pop]
      omega

private def cut (h : Nat) (L : Nat → Bool) (j : Nat) := if j≤h then L j else false

private theorem cut_bound (h : Nat) (L : Nat → Bool) (k : Nat) : pop (cut h L) k≤pop L h := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases inside : k+1≤h
    · rw [pop_agrees (L:=cut h L) (S:=L) (k+1) (fun j _ le => by simp [cut,show j≤h by omega])]
      exact pop_mono L _ _ inside
    · simpa only [pop,cut,ite_eq_right inside,Bool.toNat_false,Nat.add_zero] using ih

theorem exact_budget (M h : Nat) (ten : 10≤h) :
    Feasible M h ↔ 3*(h/7)+min (h%7) 2+3≤M := by
  constructor
  · rintro ⟨L,z,_,budget,cost,initialPrefix,run⟩
    have agree := (prefix_iff L (rowOfNat z) h).mp run
    have choices := (classify z budget).mp (fun j pos le => (agree j pos (by omega)).symm.trans (initialPrefix j pos le))
    have west : ∀ j, 1≤j → j≤h → L j=etherLeft 1 j := by
      rcases choices with rfl|rfl
      · exact fun j pos le => (agree j pos le).trans (west112 j pos)
      · exact fun j pos le => (agree j pos le).trans (west176 j pos)
    have mass : wtH z z=3 := by rcases choices with rfl|rfl <;> decide +kernel
    have actual := cost h
    rwa [pop_agrees h west,west_count,mass] at actual
  · intro budget
    let L := cut h (etherLeft 1)
    have le (j : Nat) (within : j≤h) : L j=etherLeft 1 j := by simp [L,cut,within]
    have mass : wtH 112 112=3 := by decide +kernel
    refine ⟨L,112,⟨h,fun j late => by simp [L,cut,show ¬j≤h by omega]⟩,by omega,?_,
      fun j _ tiny => le j (by omega),(prefix_iff _ _ h).mpr (fun j pos small =>
        (le j small).trans (west112 j pos).symm)⟩
    intro k
    have hcost := cut_bound h (etherLeft 1) k
    rw [west_count] at hcost
    change pop (cut h (etherLeft 1)) k+wtH 112 112≤M
    omega

theorem finite_escape (M : Nat) : ¬Feasible M (7*(M+2)) := by
  rw [exact_budget M _ (by omega)]
  omega

#print axioms exact_budget
#print axioms finite_escape
end W51.SponsorThreeCellBudget
