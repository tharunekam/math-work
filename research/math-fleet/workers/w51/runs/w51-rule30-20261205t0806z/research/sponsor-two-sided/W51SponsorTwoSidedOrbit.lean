import W51SponsorTwoSidedSearch
import Ruliology.CellularAutomata.Rule30Diagonals

/-! Relate bounded two-sided cones to the actual physical configuration,
at any starting position in time. -/
namespace W51.SponsorTwoSidedOrbit

open Ruliology.CellularAutomata
open Rule30Jen (cell rule EventuallyPeriodic cell_eq_false_of_lt)
open Rule30Realization (evol)
open Rule30Prize (center center_not_eventually_constant)
open Rule30PeriodTwoSideways (FinConfig)
open Rule30PeriodTwoWidth13 (enc testBit_enc wtH)
open W51.SponsorTwoSidedPopulation (config Pass cone)
open W51.SponsorTwoSidedSearch (frontier)

def mask (x : Int → Bool) (h : Nat) :=
  enc (fun i : Nat => if i%2=0 then x (.negSucc (i/2)) else x (.ofNat (i/2+1))) (2*h)

theorem mask_agrees (x : Int → Bool) (h : Nat) (p : Int) (west : -(h:Int)≤p) (east : p≤h) :
    config (x 0) (mask x h) p=x p := by
  cases p with
  | ofNat d =>
    cases d with
    | zero => rfl
    | succ d =>
      change ((d+1 : Nat) : Int)≤h at east
      change (mask x h).testBit (2*d+1)=_
      simp only [mask,testBit_enc,decide_eq_true (show 2*d+1<2*h by omega),Bool.true_and,
        ite_eq_right (show (2*d+1)%2≠0 by omega),show (2*d+1)/2=d by omega]
  | negSucc d =>
    change -(h:Int)≤-((d+1 : Nat) : Int) at west
    change (mask x h).testBit (2*d)=_
    simp only [mask,testBit_enc,decide_eq_true (show 2*d<2*h by omega),Bool.true_and,
      ite_eq_left (show (2*d)%2=0 by omega),show 2*d/2=d by omega]

theorem physical_floor (b : Nat → Bool) (M h : Nat) (empty : frontier b M h=[])
    (x : Int → Bool) (observed : ∀ t, t≤h → evol x t 0=b t) : M<wtH (2*h) (mask x h) := by
  apply W51.SponsorTwoSidedSearch.cone_floor b M h empty
  have at0 : x 0=b 0 := observed 0 (Nat.zero_le _)
  intro t ht
  rw [←at0]
  exact (cone _ _ t 0 (fun p lo hi => mask_agrees x h p (by omega) (by omega))).trans (observed t ht)

theorem restart (T t : Nat) (p : Int) : evol (cell T) t p=cell (T+t) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    change rule (evol (cell T) t (p-1)) (evol (cell T) t p) (evol (cell T) t (p+1))=_
    rw [ih,ih,ih]
    rfl

theorem singleton_floor (T : Nat) (b : Nat → Bool) (M h : Nat) (empty : frontier b M h=[])
    (observed : ∀ t, t≤h → center (T+t)=b t) : M<wtH (2*h) (mask (cell T) h) :=
  physical_floor b M h empty (cell T) (fun t le => (restart T t 0).trans (observed t le))

theorem singleton_row_finite (T : Nat) : FinConfig (cell T) := by
  refine ⟨T,fun p far => ?_⟩
  by_cases left : p<0
  · exact cell_eq_false_of_lt T p (by omega)
  · exact Rule30Diagonals.cell_eq_false_of_gt T p (by omega)

theorem excludes_tail (b : Nat → Bool) (all_budgets : ∀ M, ∃ h, frontier b M h=[]) :
    ¬∃ T, ∀ t, center (T+t)=b t := by
  rintro ⟨T,cells⟩
  exact (W51.SponsorTwoSidedSearch.finite_test_equivalence b).mpr all_budgets
    ⟨cell T,singleton_row_finite T,fun t => (restart T t 0).trans (cells t)⟩

theorem singleton_of_all_periodic_frontiers
    (escape : ∀ b : Nat → Bool, (∃ P, 0<P ∧ ∀ t, b (t+P)=b t) →
      (∃ i j, b i≠b j) → ∀ M, ∃ h, frontier b M h=[]) : ¬EventuallyPeriodic center := by
  rintro ⟨T,P,positive,clock⟩
  let b := fun t => center (T+t)
  have period : ∀ t, b (t+P)=b t := by
    intro t
    simpa [b,Nat.add_assoc] using clock (T+t) (by omega)
  have mixed : ∃ i j, b i≠b j := by
    apply Classical.byContradiction
    intro pure
    apply center_not_eventually_constant
    refine ⟨T,b 0,fun t late => ?_⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le late
    exact Classical.byContradiction (fun differ => pure ⟨i,0,differ⟩)
  exact excludes_tail b (escape b ⟨P,positive,period⟩ mixed) ⟨T,fun _ => rfl⟩

#print axioms mask_agrees
#print axioms physical_floor
#print axioms restart
#print axioms singleton_floor
#print axioms singleton_row_finite
#print axioms excludes_tail
#print axioms singleton_of_all_periodic_frontiers
end W51.SponsorTwoSidedOrbit
