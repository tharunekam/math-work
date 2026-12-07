import W51SponsorClockPopulation

/-! A clocked alternating realization forces both colors and hence bounds
the number of changes of color in its initial western prefix.
A solid black block becomes white in its interior after one tick and
stays white in a smaller interior at the next black wall tick. -/
namespace W51.SponsorClockTransitions

open Ruliology.CellularAutomata
open Rule30ZeroBoundary (zrow zrow_shift)
open Rule30PeriodTwoSideways (Psi u Psi_inX glue)
open Rule30PeriodTwoCoupled (altCol)
open W51.SponsorClockPopulation (finite_gap wall_period_within count_blocks gate_is_physical)
open W51.SponsorEtherCost (pop)

private theorem after_black (L : Nat → Bool) (k : Nat)
    (a : L (k+1)=true) (b : L (k+2)=true) (c : L (k+3)=true)
    (d : L (k+4)=true) (e : L (k+5)=true) : zrow L 2 (k+3)=false := by
  change xor
    (xor (L (k+5)) (L (k+4) || L (k+3)))
    ((xor (L (k+4)) (L (k+3) || L (k+2))) || (xor (L (k+3)) (L (k+2) || L (k+1))))=false
  rw [a,b,c,d,e]
  
theorem white_gap (R : Nat → Bool) (h T p d : Nat) (positive : 0<p)
    (room : d+4*(T+p)+4≤h)
    (clock : ∀ s, T≤s → 2*(s+p)+1<h → u R (s+p)=u R s) :
    ∃ j, d<j ∧ j≤d+4*(T+p)+4 ∧ Psi R j=false := by
  apply Classical.byContradiction
  intro absent
  have black (j : Nat) (lo : d<j) (hi : j≤d+4*(T+p)+4) : Psi R j=true := by
    cases bit : Psi R j with
    | false => exact False.elim (absent ⟨j,lo,hi,bit⟩)
    | true => rfl
  have hit := finite_gap (zrow (Psi R) 2) (d+2) (2*T) (2*p) (by omega) (Psi_inX R 1)
    (fun t late inside => by
      rw [←zrow_shift,←zrow_shift,show 2+(t+2*p)=(2+t)+2*p by omega]
      exact wall_period_within R T p h clock (2+t) (by omega) (by omega))
  obtain ⟨j,lo,hi,on⟩ := hit
  obtain ⟨k,rfl⟩ : ∃ k, j=k+3 := ⟨j-3,by omega⟩
  have off := after_black (Psi R) k (black _ (by omega) (by omega)) (black _ (by omega) (by omega))
    (black _ (by omega) (by omega)) (black _ (by omega) (by omega)) (black _ (by omega) (by omega))
  exact Bool.noConfusion (off.symm.trans on)

def changeAt (L : Nat → Bool) (j : Nat) : Bool := xor (L j) (L (j-1))

private theorem change_from_colors (L : Nat → Bool) (d w : Nat)
    (black : ∃ j, d<j ∧ j≤d+w ∧ L j=true) (white : ∃ j, d<j ∧ j≤d+w ∧ L j=false) :
    ∃ j, d<j ∧ j≤d+w ∧ changeAt L j=true := by
  apply Classical.byContradiction
  intro none
  have stable (k : Nat) (le : k≤w) : L (d+k)=L d := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have step : L (d+k+1)=L (d+k) := by
        have excluded : changeAt L (d+k+1)≠true := fun bit => none ⟨d+k+1,by omega,by omega,bit⟩
        change xor (L (d+k+1)) (L (d+k))≠true at excluded
        cases a : L (d+k+1) <;> cases b : L (d+k) <;> first | rfl | exact False.elim (excluded (by simp only [a,b]; decide))
      exact step.trans (ih (by omega))
  obtain ⟨b,lb,hb,on⟩ := black
  obtain ⟨c,lc,hc,off⟩ := white
  have be := stable (b-d) (by omega)
  have ce := stable (c-d) (by omega)
  rw [show d+(b-d)=b by omega,on] at be
  rw [show d+(c-d)=c by omega,off] at ce
  exact Bool.noConfusion (be.trans ce.symm)

theorem physical_change (L R : Nat → Bool) (h T p d : Nat) (positive : 0<p)
    (room : d+(4*(T+p)+4)≤h)
    (clock : ∀ s, T≤s → 2*(s+p)+1<h → u R (s+p)=u R s)
    (trace : ∀ t, t≤h → Rule30Realization.evol (glue L R) t 0=altCol t) :
    ∃ j, d<j ∧ j≤d+(4*(T+p)+4) ∧ changeAt L j=true := by
  have same := (W51.SponsorSidewaysMass.prefix_iff L R h).mp trace
  apply change_from_colors L d (4*(T+p)+4)
  · obtain ⟨j,lo,hi,on⟩ := finite_gap (Psi R) d (2*T) (2*p) (by omega) (Psi_inX R 0)
      (fun t late inside => wall_period_within R T p h clock t late (by omega))
    exact ⟨j,lo,by omega,(same j (by omega) (by omega)).trans on⟩
  · obtain ⟨j,lo,hi,off⟩ := white_gap R h T p d positive (by omega) clock
    exact ⟨j,lo,by omega,(same j (by omega) (by omega)).trans off⟩

theorem change_population (L R : Nat → Bool) (h T p : Nat) (positive : 0<p)
    (clock : ∀ s, T≤s → 2*(s+p)+1<h → u R (s+p)=u R s)
    (trace : ∀ t, t≤h → Rule30Realization.evol (glue L R) t 0=altCol t) :
    h/(4*(T+p)+4)≤pop (changeAt L) h := by
  let w := 4*(T+p)+4
  let extend := fun j => if j≤h then changeAt L j else true
  have allGap (d : Nat) : ∃ j, d<j ∧ j≤d+w ∧ extend j=true := by
    by_cases room : d+w≤h
    · obtain ⟨j,lo,hi,bit⟩ := physical_change L R h T p d positive room clock trace
      exact ⟨j,lo,hi,by simp [extend,show j≤h by change d+(4*(T+p)+4)≤h at room; omega,bit]⟩
    · refine ⟨d+w,by dsimp [w]; omega,Nat.le_refl _,?_⟩
      simp [extend,room]
  have count (k : Nat) (inside : k≤h) : pop extend k=pop (changeAt L) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pop,pop,ih (by omega)]; simp [extend,inside]
  have result := count_blocks extend w allGap h
  rw [count h (Nat.le_refl _)] at result
  exact result

theorem physical_deadline (L R : Nat → Bool) (h T p M : Nat) (positive : 0<p)
    (few : pop (changeAt L) h≤M) (long : (4*(T+p)+4)*(M+1)≤h)
    (trace : ∀ t, t≤h → Rule30Realization.evol (glue L R) t 0=altCol t) :
    ∃ s, T≤s ∧ 2*(s+p)+1<h ∧
      Rule30Realization.evol (glue L R) (2*(s+p)+1) 1≠Rule30Realization.evol (glue L R) (2*s+1) 1 := by
  apply Classical.byContradiction
  intro none
  have clock (s : Nat) (late : T≤s) (room : 2*(s+p)+1<h) : u R (s+p)=u R s := by
    apply Classical.byContradiction
    intro different
    apply none ⟨s,late,room,?_⟩
    rw [gate_is_physical L R h (2*(s+p)+1) (by omega) trace,gate_is_physical L R h (2*s+1) (by omega) trace]
    exact different
  have low := change_population L R h T p positive clock trace
  have floor : M+1≤h/(4*(T+p)+4) := (Nat.le_div_iff_mul_le (by omega : 0<4*(T+p)+4)).mpr (by
    rw [Nat.mul_comm]; exact long)
  omega

#print axioms white_gap
#print axioms physical_change
#print axioms change_population
#print axioms physical_deadline
end W51.SponsorClockTransitions
