import W51SponsorBlackSiteCertificate

/-! The sparse black-site search is a complete decision procedure for any
fixed population and time horizon. The automatically chosen first discrepancy
works whenever the ordinary full cone frontier is empty. -/
namespace W51.SponsorBlackSiteDecision

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13 (wtH wtH_congr wtH_mono wtH_le_total)
open W51.SponsorTwoSidedPopulation (Pass)
open W51.SponsorTwoSidedPacked (atCenter atCenter_eq)
open W51.SponsorTwoSidedSearch (frontier cone_floor)
open W51.SponsorBlackSiteCertificate (check correct findMismatch)

def autoCheck (b : Nat → Bool) (M H : Nat) : Bool :=
  check b H (fun z => findMismatch b z H) M 0 0

theorem automatic_mismatch (b : Nat → Bool) (H z : Nat) (bad : ¬Pass b z H) :
    correct b H (fun y => findMismatch b y H) z=true := by
  let p := fun t => atCenter (b 0) z t != b t
  cases found : (List.range (H+1)).find? p with
  | none =>
    exfalso
    apply bad
    intro t bound
    have no := List.find?_eq_none.mp found t (List.mem_range.mpr (by omega))
    have eq : atCenter (b 0) z t=b t := by simpa [p] using no
    exact (atCenter_eq _ _ _).symm.trans eq
  | some t =>
    have within := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have mismatch := List.find?_some found
    have exactTime : findMismatch b z H=t := by
      unfold findMismatch
      change ((List.range (H+1)).find? p).getD (H+1)=t
      rw [found]; rfl
    change (decide (findMismatch b z H≤H) && p (findMismatch b z H))=true
    rw [exactTime]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),mismatch⟩

theorem insert_cost (z j : Nat) (small : z<2^j) :
    wtH (z+2^j) (z+2^j) ≤ wtH z z+1 := by
  have size : z+2^j<2^(j+1) := by rw [Nat.pow_succ]; omega
  have cap := W51.SponsorPopulationDeadline.total_count (j+1) (z+2^j) size
  have low : wtH j (z+2^j)=wtH j z := wtH_congr j (fun i lt => by
    rw [Nat.add_comm z, Nat.testBit_two_pow_add_gt lt])
  have last : (z+2^j).testBit j=true := by
    rw [Nat.add_comm z,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow small]; rfl
  have earlier := wtH_mono z (show j≤2*j by omega)
  have all := wtH_le_total z j
  have sub : wtH (j+1) (z+2^j)=wtH j z+1 := by
    change wtH j (z+2^j)+(if (z+2^j).testBit j=true then 1 else 0)=wtH j z+1
    rw [low,last]; rfl
  rw [sub] at cap
  exact Nat.le_trans cap (Nat.add_le_add_right (Nat.le_trans earlier all) 1)

theorem complete (b : Nat → Bool) (M H : Nat) (dead : frontier b M H=[]) :
    autoCheck b M H=true := by
  let d := fun z => findMismatch b z H
  have correctNode (z : Nat) (low : wtH z z≤M) : correct b H d z=true := by
    apply automatic_mismatch
    intro pass
    have heavy := cone_floor b M H dead z pass
    have cap := wtH_le_total z H
    omega
  have visit (r start z : Nat) (small : z<2^start) (room : wtH z z+r≤M) :
      check b H d r start z=true := by
    induction r generalizing start z with
    | zero => exact correctNode z (by omega)
    | succ r ih =>
      rw [check,Bool.and_eq_true_iff]
      refine ⟨correctNode z (by omega),List.all_eq_true.mpr ?_⟩
      intro k _
      let j := start+k
      have narrow := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_of_le (by decide : 1<2) (show start≤j by dsimp [j]; omega))
      have size : z+2^j<2^(j+1) := by rw [Nat.pow_succ]; omega
      have cost := insert_cost z j narrow
      exact ih (j+1) (z+2^j) size (by omega)
  exact visit M 0 0 (by decide) (by simp [wtH])

theorem exact_check (b : Nat → Bool) (M H : Nat) :
    autoCheck b M H=true ↔ frontier b M H=[] :=
  ⟨W51.SponsorBlackSiteCertificate.empty b H M _,complete b M H⟩

theorem cq01_iff_automatic : Rule30PeriodTwoCoupled.CQ01 ↔
    ∀ M, ∃ H, autoCheck Rule30PeriodTwoCoupled.altCol M H=true := by
  rw [W51.SponsorTwoSidedSearch.cq01_iff_empty_frontiers]
  simp only [exact_check]

#print axioms automatic_mismatch
#print axioms insert_cost
#print axioms complete
#print axioms exact_check
#print axioms cq01_iff_automatic
end W51.SponsorBlackSiteDecision
