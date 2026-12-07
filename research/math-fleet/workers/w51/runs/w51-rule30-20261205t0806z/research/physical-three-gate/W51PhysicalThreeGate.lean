import W51CodedWallComplexity
import Ruliology.CellularAutomata.Rule30PeriodThreeWestCut

/-! A necessary condition on an actual singleton column with a period-three
011 suffix. Phil Lopez's zero-boundary cut supplies the physical triple code.
The coded-wall theorem bounds the factor counts of every tail of the sampled
eastern neighbor. -/
namespace W51.PhysicalThreeGate
open Ruliology.CellularAutomata
open Rule30Realization (seed evol_seed)
open Rule30Jen (cell)
open Rule30PeriodThreeWestCut (Wall gate single_seed_reduction)
open Rule30ZeroBoundary (zrow zrow_shift zrow_edge L_eq_zrow)
open Rule30ZeroWallDiagonals (factorCount countBelow_le_of_imp blk code_congr)
open W51.CodedWallComplexity (coded_excess uniform_reads)

private theorem suffix_le (f : Nat → Bool) (a n : Nat) :
    factorCount (fun k => f (a+k)) n≤factorCount f n := by
  apply countBelow_le_of_imp
  intro c _ seen
  obtain ⟨i,hit⟩ := seen
  refine ⟨a+i,?_⟩
  have eq : blk f (a+i) n=blk (fun k => f (a+k)) i n := by
    apply code_congr
    intro u _
    exact congrArg f (by omega)
  exact eq.trans hit

private theorem at_cut {T : Nat} (old : 3≤T) (wall : Wall seed T 0) :
    ∀ K,∃ N,∀ n,N≤n → n+K<factorCount (fun k => gate seed T 0 (k+1)) n := by
  obtain ⟨s,black,finite,encoded⟩ := single_seed_reduction old wall
  let y := fun k : Nat => s (-(k : Int))
  let m := T-2
  have pos : 1≤m := by dsimp only [m]; omega
  have last : y m=true := black
  have beyond (k : Nat) (high : m<k) : y k=false := finite _ (by
    change -(k : Int) < -((T-2 : Nat) : Int)
    dsimp only [m] at high
    omega)
  let row := zrow y 1
  let f := fun k => gate seed T 0 (k+1)
  have edge := zrow_edge pos last beyond 1
  have atTime (t : Nat) : zrow row t 1=Rule30DrivenLeft.L (fun _ => false) s (1+t) (-1) := by
    change zrow (zrow y 1) t 1=_
    rw [←zrow_shift y 1 t 1]
    exact (L_eq_zrow s (1+t) 1 (by decide)).symm
  apply coded_excess (L:=row) (f:=f) (q:=3) (a:=0) (m:=m+1) (by decide) (by omega) edge.1 edge.2
  apply uniform_reads _ _ _ (by decide) (fun b r => if r=2 then !b else b)
  intro i r hr
  have e := encoded i
  change [Rule30DrivenLeft.L (fun _ => false) s (3*i+1) (-1),
      Rule30DrivenLeft.L (fun _ => false) s (3*i+2) (-1),
      Rule30DrivenLeft.L (fun _ => false) s (3*i+3) (-1)] = [f i,f i,!(f i)] at e
  rw [atTime]
  have places : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases places with h|h|h
  · subst r
    rw [show 1+(3*i+0)=3*i+1 by omega]
    exact congrArg (fun l : List Bool => l.getD 0 false) e
  · subst r
    rw [show 1+(3*i+1)=3*i+2 by omega]
    exact congrArg (fun l : List Bool => l.getD 1 false) e
  · subst r
    rw [show 1+(3*i+2)=3*i+3 by omega]
    exact congrArg (fun l : List Bool => l.getD 2 false) e

/-- Every tail of the eastern neighbor sampled at the white phase of a
physical singleton 011 wall has unbounded factor-count excess. -/
theorem physical_gate_excess {T : Nat} (wall : Wall seed T 0) (a : Nat) :
    ∀ K,∃ N,∀ n,N≤n → n+K<factorCount (fun k => gate seed T 0 (a+k)) n := by
  let U := T+3*(a+1)
  have later : Wall seed U 0 := by
    intro k
    have eq : U+3*k=T+3*(a+1+k) := by dsimp [U]; omega
    simpa only [eq] using wall (a+1+k)
  have atLeast : 3≤U := by dsimp only [U]; omega
  have wide := at_cut atLeast later
  let f := fun k => gate seed T 0 (a+k)
  have eq : (fun k => gate seed U 0 (k+1))=(fun k => f (2+k)) := by
    funext k
    simp only [f,gate]
    rw [show U+3*(k+1)=T+3*(a+(2+k)) by dsimp only [U]; omega]
  rw [eq] at wide
  intro K
  obtain ⟨N,h⟩ := wide K
  exact ⟨N,fun n hn => Nat.lt_of_lt_of_le (h n hn) (suffix_le f 2 n)⟩

/-- A bounded-excess subsequence on any tail of the actual eastern samples
refutes that proposed physical period-three wall. -/
theorem exclude_wall {T a K : Nat}
    (simple : ∀ N,∃ n,N≤n ∧ factorCount (fun k => gate seed T 0 (a+k)) n≤n+K) :
    ¬Wall seed T 0 := by
  intro wall
  obtain ⟨N,wide⟩ := physical_gate_excess wall a K
  obtain ⟨n,late,small⟩ := simple N
  exact Nat.not_lt_of_ge small (wide n late)

/-- The same consequence in the sponsor's standard singleton cell coordinates.
The initial white of each 011 block is the phase sampled on column +1. -/
theorem singleton_011_gate_excess {T : Nat}
    (clock : ∀ u,cell (T+u) 0=decide (u%3≠0)) (a : Nat) :
    ∀ K,∃ N,∀ n,N≤n → n+K<factorCount (fun k => cell (T+3*(a+k)) 1) n := by
  have wall : Wall seed T 0 := by
    intro k
    simp only [evol_seed]
    have first := clock (3*k)
    have second := clock (3*k+1)
    have third := clock (3*k+2)
    refine ⟨first.trans (decide_eq_false (by omega)),?_,?_⟩
    · rw [show T+3*k+1=T+(3*k+1) by omega]
      exact second.trans (decide_eq_true (by omega))
    · rw [show T+3*k+2=T+(3*k+2) by omega]
      exact third.trans (decide_eq_true (by omega))
  simpa only [gate,evol_seed,Int.zero_add] using physical_gate_excess wall a

#print axioms singleton_011_gate_excess
#print axioms physical_gate_excess
#print axioms exclude_wall
end W51.PhysicalThreeGate
