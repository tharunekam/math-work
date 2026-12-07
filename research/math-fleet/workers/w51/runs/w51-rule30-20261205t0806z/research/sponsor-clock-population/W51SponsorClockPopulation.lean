import W51SponsorGateGap

/-! Explicit spatial population from a repeated temporal clock. We combine
the sponsor's zero-run localization and quantitative Jen clock (David
Condrey's finite-window form) by truncating at the *start* of a proposed
gap. The truncate depth then cancels out of the clock inequality. -/
namespace W51.SponsorClockPopulation

open Ruliology.CellularAutomata
open Rule30ZeroBoundary (zrow truncate truncate_fin zero_run_local last_black jen_clock)
open Rule30PeriodTwoSideways (Psi u Psi_inX Psi_free glue)
open Rule30PeriodTwoCoupled (altCol)
open W51.SponsorEtherCost (pop)

private theorem pop_le (L : Nat → Bool) (a b : Nat) (le : a≤b) : pop L a≤pop L b := by
  induction b with
  | zero => have eq : a=0 := by omega
            subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a=b+1
    · subst a; exact Nat.le_refl _
    · have old := ih (by omega)
      rw [pop]; omega

theorem count_blocks (L : Nat → Bool) (w : Nat)
    (gaps : ∀ d, ∃ j, d<j ∧ j≤d+w ∧ L j=true) (h : Nat) : h/w≤pop L h := by
  have full (q : Nat) : q≤pop L (q*w) := by
    induction q with
    | zero => exact Nat.zero_le _
    | succ q ih =>
      obtain ⟨j,lo,hi,black⟩ := gaps (q*w)
      obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
      have before := pop_le L (q*w) i (by omega)
      have after := pop_le L (i+1) ((q+1)*w) (by rw [Nat.add_mul]; omega)
      rw [pop,black] at after
      simp only [Bool.toNat_true] at after
      omega
  exact Nat.le_trans (full (h/w)) (pop_le L _ _ (Nat.div_mul_le_self h w))

#print axioms count_blocks

theorem forced_population (R : Nat → Bool) (T p : Nat) (positive : 0<p)
    (clock : ∀ s, T≤s → u R (s+p)=u R s) (h : Nat) :
    h/(4*(T+p))≤pop (Psi R) h :=
  count_blocks _ _ (gate_gap R T p positive clock) h

#print axioms forced_population

theorem physical_window_population (L R : Nat → Bool) (h T p : Nat) (positive : 0<p)
    (clock : ∀ s, T≤s → u R (s+p)=u R s)
    (trace : ∀ t, t≤h → Rule30Realization.evol (glue L R) t 0=altCol t) :
    h/(4*(T+p))≤pop L h := by
  have same := (W51.SponsorSidewaysMass.prefix_iff L R h).mp trace
  have count (k : Nat) (within : k≤h) : pop L k=pop (Psi R) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pop,pop,ih (by omega),same _ (by omega) within]
  rw [count h (Nat.le_refl _)]
  exact forced_population R T p positive clock h

#print axioms physical_window_population

theorem wall_period_within (R : Nat → Bool) (T p h : Nat)
    (clock : ∀ s, T≤s → 2*(s+p)+1<h → u R (s+p)=u R s)
    (t : Nat) (late : 2*T≤t) (inside : t+2*p<h) :
    zrow (Psi R) (t+2*p) 1=zrow (Psi R) t 1 := by
  obtain ⟨s,rfl|rfl⟩ : ∃ s, t=2*s ∨ t=2*s+1 := ⟨t/2,by omega⟩
  · rw [show 2*s+2*p=2*(s+p) by omega,Psi_inX R (s+p),Psi_inX R s]
  · rw [show 2*s+1+2*p=2*(s+p)+1 by omega,Psi_free,Psi_free]
    exact congrArg (!·) (clock s (by omega) (by omega))

#print axioms wall_period_within

theorem finite_window_population (L R : Nat → Bool) (h T p : Nat) (positive : 0<p)
    (clock : ∀ s, T≤s → 2*(s+p)+1<h → u R (s+p)=u R s)
    (trace : ∀ t, t≤h → Rule30Realization.evol (glue L R) t 0=altCol t) :
    h/(4*(T+p))≤pop L h := by
  let w := 4*(T+p)
  have same := (W51.SponsorSidewaysMass.prefix_iff L R h).mp trace
  have gap (d : Nat) (within : d+w≤h) : ∃ j, d<j ∧ j≤d+w ∧ L j=true := by
    have hit := finite_gap (Psi R) d (2*T) (2*p) (by omega) (Psi_inX R 0)
      (fun t late before => wall_period_within R T p h clock t late (by dsimp [w] at within; omega))
    obtain ⟨j,lo,hi,black⟩ := hit
    have endbit : j≤d+w := by dsimp [w]; omega
    exact ⟨j,lo,endbit,(same j (by omega) (by omega)).trans black⟩
  let dense := fun j => if j≤h then L j else true
  have allGap (d : Nat) : ∃ j, d<j ∧ j≤d+w ∧ dense j=true := by
    by_cases within : d+w≤h
    · obtain ⟨j,lo,hi,black⟩ := gap d within
      exact ⟨j,lo,hi,by simp [dense,show j≤h by omega,black]⟩
    · refine ⟨d+w,by dsimp [w]; omega,Nat.le_refl _,?_⟩
      simp [dense,within]
  have count (k : Nat) (within : k≤h) : pop dense k=pop L k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pop,pop,ih (by omega)]; simp [dense,within]
  have lower := count_blocks dense w allGap h
  rw [count h (Nat.le_refl _)] at lower
  exact lower

#print axioms finite_window_population

/-- A population-dependent deadline for a mismatch in every proposed gate
clock, given alternating physical center samples through the deadline. -/
theorem gate_deadline (L R : Nat → Bool) (h T p M : Nat) (positive : 0<p)
    (population : pop L h≤M) (long : 4*(T+p)*(M+1)≤h)
    (trace : ∀ t, t≤h → Rule30Realization.evol (glue L R) t 0=altCol t) :
    ∃ s, T≤s ∧ 2*(s+p)+1<h ∧ u R (s+p)≠u R s := by
  apply Classical.byContradiction
  intro none
  have clock (s : Nat) (late : T≤s) (within : 2*(s+p)+1<h) : u R (s+p)=u R s := by
    apply Classical.byContradiction
    intro different
    exact none ⟨s,late,within,different⟩
  have low := finite_window_population L R h T p positive clock trace
  have floor : M+1≤h/(4*(T+p)) := (Nat.le_div_iff_mul_le (by omega : 0<4*(T+p))).mpr (by
    rw [Nat.mul_comm]; exact long)
  omega

#print axioms gate_deadline

theorem gate_is_physical (L R : Nat → Bool) (h t : Nat) (inside : t≤h)
    (trace : ∀ v, v≤h → Rule30Realization.evol (glue L R) v 0=altCol v) :
    Rule30Realization.evol (glue L R) t 1=Rule30Ether.drv altCol R t 1 := by
  have same := (W51.SponsorSidewaysMass.prefix_iff L R h).mp trace
  have near := W51.SponsorTwoSidedPopulation.cone (glue L R) (glue (Psi R) R) t 1 (by
    intro p lo hi
    by_cases neg : p<0
    · simp only [glue,ite_eq_left neg]
      exact same _ (by omega) (by omega)
    · simp only [glue,ite_eq_right neg])
  exact near.trans ((Rule30PeriodTwoSideways.evol_glue (Psi R) R (Psi_inX R) (Psi_free R) t 1).trans rfl)

#print axioms gate_is_physical

theorem physical_gate_deadline (L R : Nat → Bool) (h T p M : Nat) (positive : 0<p)
    (population : pop L h≤M) (long : 4*(T+p)*(M+1)≤h)
    (trace : ∀ t, t≤h → Rule30Realization.evol (glue L R) t 0=altCol t) :
    ∃ s, T≤s ∧ 2*(s+p)+1<h ∧
      Rule30Realization.evol (glue L R) (2*(s+p)+1) 1≠Rule30Realization.evol (glue L R) (2*s+1) 1 := by
  obtain ⟨s,late,inside,diff⟩ := gate_deadline L R h T p M positive population long trace
  refine ⟨s,late,inside,?_⟩
  rw [gate_is_physical L R h _ (by omega) trace,gate_is_physical L R h _ (by omega) trace]
  exact diff

#print axioms physical_gate_deadline

end W51.SponsorClockPopulation
