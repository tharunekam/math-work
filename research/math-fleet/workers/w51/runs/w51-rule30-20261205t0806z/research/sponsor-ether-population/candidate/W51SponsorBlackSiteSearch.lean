import W51SponsorPopulationDeadline

/-! Enumerate a seed by inserting one black site at a time in increasing
encoded order. A failed parent at time d requires its next new bit to
occur below index 2d. The completeness proof needs checked failures
only for previously reached parents of smaller population. -/
namespace W51.SponsorBlackSiteSearch

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13 (enc testBit_enc wtH wtH_mono wtH_le_total)
open W51.SponsorTwoSidedPopulation (Pass local_pass)

def initialPrefix (y n : Nat) := enc (fun i => y.testBit i) n

inductive Reached (death : Nat → Nat) : Nat → Nat → Nat → Prop
  | empty : Reached death 0 0 0
  | add {m start prior y j : Nat} :
      Reached death m start prior → start≤j → prior=initialPrefix y j → y.testBit j=true →
      j<2*death prior → Reached death (m+1) (j+1) (initialPrefix y (j+1))

theorem contains_all_prefixes (b : Nat → Bool) (death : Nat → Nat) (M H y : Nat)
    (earlier : ∀ m start prior, Reached death m start prior → m<M → ¬Pass b prior (death prior))
    (budget : wtH y y≤M) (valid : Pass b y H) :
    ∀ n, n≤2*H → ∃ start, start≤n ∧ Reached death (wtH n y) start (initialPrefix y n) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨0,Nat.le_refl _,Reached.empty⟩
  | succ n ih =>
    intro within
    obtain ⟨start,lo,prior⟩ := ih (by omega)
    cases bit : y.testBit n with
    | false =>
      have eq : initialPrefix y (n+1)=initialPrefix y n := by simp [initialPrefix,enc,bit]
      have cost : wtH (n+1) y=wtH n y := by simp [wtH,bit]
      rw [eq,cost]
      exact ⟨start,by omega,prior⟩
    | true =>
      have cost : wtH (n+1) y=wtH n y+1 := by simp [wtH,bit]
      have monotoneCost := wtH_mono y (show n+1≤2*(n+1) by omega)
      have total := wtH_le_total y (n+1)
      have room : wtH n y<M := by omega
      have small : n<2*death (initialPrefix y n) := by
        apply Classical.byContradiction
        intro nope
        have before : death (initialPrefix y n)≤H := by omega
        apply earlier _ _ _ prior room
        apply local_pass b y (initialPrefix y n) (death (initialPrefix y n)) _
          (fun t le => valid t (by omega))
        intro i inside
        simp [initialPrefix,testBit_enc,show i<n by omega]
      rw [cost]
      exact ⟨n+1,Nat.le_refl _,Reached.add prior lo rfl bit small⟩

theorem exhaustive (b : Nat → Bool) (death : Nat → Nat) (M H : Nat)
    (earlier : ∀ m start prior, Reached death m start prior → m<M → ¬Pass b prior (death prior))
    (checked : ∀ m start z, Reached death m start z → m≤M → ¬Pass b z H) :
    ∀ y, wtH y y≤M → ¬Pass b y H := by
  intro y budget survives
  obtain ⟨start,_,member⟩ := contains_all_prefixes b death M H y earlier budget survives (2*H) (Nat.le_refl _)
  have total := wtH_le_total y H
  apply checked _ _ _ member (by omega)
  apply local_pass b y (initialPrefix y (2*H)) H _ survives
  intro i inside
  simp [initialPrefix,testBit_enc,inside]

#print axioms contains_all_prefixes
#print axioms exhaustive
end W51.SponsorBlackSiteSearch
