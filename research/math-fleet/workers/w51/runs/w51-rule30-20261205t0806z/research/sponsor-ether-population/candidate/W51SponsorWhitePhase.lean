import W51SponsorFiveCellClassification
import W51SponsorThreeCellBudget

/-! A white-start alternating center can survive h steps with at most
ceil(h / 7) + 1 initially black exterior sites. Start the sponsor's 31
gate in phase three and shift the verified coupled orbit one actual tick.
The right half becomes the single black cell at position six. -/
namespace W51.SponsorWhitePhase

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30PeriodTwoCoupled (altCol etherLeft etherLeft_zbl ether3_col1_black ether3_free_bits
  etherLeft_period_four etherLeft_depth_add_seven)
open Rule30PeriodTwoSideways (u glue gluedRun evol_glue FinConfig)
open Rule30ZeroBoundary.IntegerForm (rowOfNat)
open Rule30PeriodTwoWidth13 (wtH)
open W51.SponsorTwoSidedPopulation (config finite cone)
open W51.SponsorTwoSidedOrbit (mask mask_agrees)
open W51.SponsorEtherCost (pop)

private def x := glue (etherLeft 3) (rowOfNat 31)
def row := evol x 1

private theorem full (t : Nat) (p : Int) : evol x t p=gluedRun (etherLeft 3) (rowOfNat 31) t p := by
  apply evol_glue _ _ ether3_col1_black
  intro s
  change _= !u (rowOfNat 31) s
  rw [ether3_free_bits,W51.SponsorFiveCellClassification.gate31]
  rcases Nat.mod_two_eq_zero_or_one s with e|e <;> simp [e]

private theorem restart (z : Int → Bool) (t : Nat) (p : Int) : evol (evol z 1) t p=evol z (t+1) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    change Rule30Jen.rule (evol (evol z 1) t (p-1)) (evol (evol z 1) t p) (evol (evol z 1) t (p+1))=
      Rule30Jen.rule (evol z (t+1) (p-1)) (evol z (t+1) p) (evol z (t+1) (p+1))
    rw [ih,ih,ih]

theorem center (t : Nat) : evol row t 0= !altCol t := by
  unfold row
  rw [restart,full,Rule30PeriodTwoSideways.gluedRun_zero,Rule30PeriodTwoCoupled.altCol_succ]

theorem west (i : Nat) : row (.negSucc i)=etherLeft 0 (i+1) := by
  unfold row
  rw [full]
  unfold gluedRun
  rw [ite_eq_left (Int.negSucc_lt_zero i)]
  change Rule30ZeroBoundary.zrow (etherLeft 3) 1 (i+1)=_
  rw [etherLeft_zbl]
  exact congrFun (etherLeft_period_four 0) _

theorem east (i : Nat) : row (.ofNat (i+1))=rowOfNat 32 (i+1) := by
  unfold row
  rw [full]
  change Rule30Ether.drv altCol (rowOfNat 31) 1 (i+1)=_
  exact ((Rule30PeriodTwoSideways.drv_altCol_rowOfNat_even_odd 31 0).2 i).trans
    (congrArg (fun z => rowOfNat z (i+1)) (show Rule30PeriodTwoSideways.FR1 31=32 by decide))

private theorem seven (h : Nat) : pop (etherLeft 0) (h+7)=pop (etherLeft 0) h+1 := by
  induction h with
  | zero => decide +kernel
  | succ h ih =>
    change pop _ (h+7)+(etherLeft 0 (h+1+7)).toNat=pop _ h+(etherLeft 0 (h+1)).toNat+1
    rw [ih,etherLeft_depth_add_seven 0 (by omega)]
    omega

theorem west_count (h : Nat) : pop (etherLeft 0) h=h/7+min (h%7) 1 := by
  have blocks (q r : Nat) : pop (etherLeft 0) (7*q+r)=q+pop (etherLeft 0) r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 7*(q+1)+r=(7*q+r)+7 by omega,seven,ih]
      omega
  have tails : ∀ r : Fin 7, pop (etherLeft 0) r.val=min r.val 1 := by decide +kernel
  have v := blocks (h/7) (h%7)
  rw [show 7*(h/7)+h%7=h by omega,tails ⟨h%7,Nat.mod_lt _ (by decide)⟩] at v
  exact v

def exterior (x : Int → Bool) (h : Nat) :=
  pop (fun j => x (-(j:Int))) h+pop (fun j => x (j:Int)) h

private theorem pop_match (A B : Nat → Bool) (h : Nat)
    (eq : ∀ i, i<h → A (i+1)=B (i+1)) : pop A h=pop B h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [pop,pop,ih (fun i small => eq i (by omega)),eq h (by omega)]

theorem row_cost (h : Nat) : exterior row h=h/7+min (h%7) 1+wtH h 32 := by
  unfold exterior
  have a := pop_match (fun j => row (-(j:Int))) (etherLeft 0) h (fun i _ => west i)
  have b := pop_match (fun j => row (j:Int)) (rowOfNat 32) h (fun i _ => east i)
  rw [a,b,west_count,W51.SponsorEtherOptimum.right_pop]

theorem outside_mask (x : Int → Bool) (h : Nat) (p : Int) (outside : h<p.natAbs) :
    config (x 0) (mask x h) p=false := by
  have off (i : Nat) (far : 2*h≤i) : (mask x h).testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Rule30PeriodTwoWidth13.enc_lt _ _)
      (Nat.pow_le_pow_of_le (by decide) far))
  cases p with
  | negSucc d => exact off _ (by change h<d+1 at outside; omega)
  | ofNat d =>
    cases d with
    | zero => simp at outside
    | succ d => exact off _ (by change h<d+1 at outside; omega)

theorem finite_window (h : Nat) : ∃ y : Int → Bool, FinConfig y ∧
    (∀ p : Int, h<p.natAbs → y p=false) ∧ (∀ t, t≤h → evol y t 0= !altCol t) ∧ exterior y h≤h/7+min (h%7) 1+1 := by
  let y := config (row 0) (mask row h)
  have equal (p : Int) (west : -(h:Int)≤p) (east : p≤h) : y p=row p := mask_agrees row h p west east
  refine ⟨y,finite _ _,outside_mask row h,fun t le => (cone y row t 0 (fun p lo hi => equal p (by omega) (by omega))).trans (center t),?_⟩
  have a := pop_match (fun j => y (-(j:Int))) (fun j => row (-(j:Int))) h
    (fun i le => equal _ (by omega) (by omega))
  have b := pop_match (fun j => y (j:Int)) (fun j => row (j:Int)) h
    (fun i le => equal _ (by omega) (by omega))
  have same : exterior y h=exterior row h := by unfold exterior; rw [a,b]
  have budget := Nat.le_trans (Rule30PeriodTwoWidth13.wtH_mono 32 (show h≤2*h by omega))
    (Rule30PeriodTwoWidth13.wtH_le_total 32 h)
  have one : wtH 32 32=1 := by decide
  rw [same,row_cost]
  omega

#print axioms center
#print axioms west
#print axioms east
#print axioms west_count
#print axioms row_cost
#print axioms outside_mask
#print axioms finite_window
end W51.SponsorWhitePhase
