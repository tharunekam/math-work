import W51SponsorMaskedGap
import W51SponsorSingletonGateDeadline

/-! Population deadlines for masked defects in an arbitrary proposed
center period. The initial black center fixes a real western moving
edge even when all initially black western sites are far apart. -/
namespace W51.SponsorMaskedPopulation

open Ruliology.CellularAutomata
open Rule30Jen (cell)
open Rule30Realization (evol)
open W51.SponsorMaskedGap (mask masked_gap)
open W51.SponsorEtherCost (pop)
open W51.SponsorClockPopulation (count_blocks)

theorem population (x : Int → Bool) (h T p : Nat) (positive : 0<p) (black : x 0=true)
    (center : ∀ t, T≤t → t+p≤h → evol x (t+p) 0=evol x t 0)
    (masked : ∀ t, T≤t → t+p<h → mask x (t+p) 0=mask x t 0) :
    h/(2*(T+p))≤pop (fun j : Nat => x (-(j:Int))) h := by
  let w := 2*(T+p)
  let L := fun j : Nat => x (-(j:Int))
  let extend := fun j => if j≤h then L j else true
  have gap (d : Nat) : ∃ j, d<j ∧ j≤d+w ∧ extend j=true := by
    by_cases room : d+w≤h
    · obtain ⟨j,lo,hi,on⟩ := masked_gap x d T p positive black
        (fun t late inside => center t late (by dsimp [w] at room; omega))
        (fun t late inside => masked t late (by dsimp [w] at room; omega))
      refine ⟨j,lo,hi,?_⟩
      simp only [extend,ite_eq_left (show j≤h by dsimp [w] at room; omega),L,on]
    · refine ⟨d+w,by dsimp [w]; omega,Nat.le_refl _,?_⟩
      simp [extend,room]
  have count (k : Nat) (inRange : k≤h) : pop extend k=pop L k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pop,pop,ih (by omega)]
      simp [extend,inRange]
  have result := count_blocks extend w gap h
  rw [count h (Nat.le_refl _)] at result
  exact result

/-- When the center repeats, the detected mismatch must be visible at
the actual eastern site during a white center tick. -/
theorem white_site_defect (x : Int → Bool) (h T p M : Nat) (positive : 0<p)
    (black : x 0=true) (mass : pop (fun j : Nat => x (-(j:Int))) h≤M)
    (long : 2*(T+p)*(M+1)≤h)
    (center : ∀ t, T≤t → t+p≤h → evol x (t+p) 0=evol x t 0) :
    ∃ t, T≤t ∧ t+p<h ∧ evol x t 0=false ∧ evol x (t+p) 1≠evol x t 1 := by
  apply Classical.byContradiction
  intro absent
  have masked (t : Nat) (late : T≤t) (inside : t+p<h) : mask x (t+p) 0=mask x t 0 := by
    unfold mask
    rw [center t late (by omega)]
    cases col : evol x t 0 with
    | true => rfl
    | false =>
      have eq : evol x (t+p) 1=evol x t 1 := Classical.byContradiction
        (fun different => absent ⟨t,late,inside,col,different⟩)
      exact congrArg (fun b => false || b) eq
  have low := population x h T p positive black center masked
  have high : M+1≤h/(2*(T+p)) := (Nat.le_div_iff_mul_le (by omega : 0<2*(T+p))).mpr (by
    rw [Nat.mul_comm]; exact long)
  omega

/-- A deadline for an arbitrary word on the single-seed orbit. -/
theorem singleton_defect (A h T p : Nat) (positive : 0<p) (black : cell A 0=true)
    (long : 2*(T+p)*(W51.SponsorSingletonGateDeadline.westMass A+1)≤h)
    (center : ∀ t, T≤t → t+p≤h → cell (A+(t+p)) 0=cell (A+t) 0) :
    ∃ t, T≤t ∧ t+p<h ∧ cell (A+t) 0=false ∧ cell (A+(t+p)) 1≠cell (A+t) 1 := by
  have result := white_site_defect (cell A) h T p _ positive black
    (W51.SponsorSingletonGateDeadline.mass_bound A h) long (by
      intro t late inside
      simpa only [W51.SponsorSingletonGateDeadline.restarts] using center t late inside)
  simpa only [W51.SponsorSingletonGateDeadline.restarts] using result

#print axioms population
#print axioms white_site_defect
#print axioms singleton_defect
end W51.SponsorMaskedPopulation
