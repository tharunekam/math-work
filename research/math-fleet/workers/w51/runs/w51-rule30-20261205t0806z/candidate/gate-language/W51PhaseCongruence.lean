import W51PhaseTower
import W51RecurringFork

/-! A compatible choice of aperiodic sections indexed by every positive
modulus. Conditional on a center clock, they occur in one white phase. -/

namespace W51.PhaseCongruence

open W51.GateLanguage W51.PhaseTower W51.RecurringFork W51.StrobedStrip

private theorem sub_periodic (b : Nat → Bool) (periodic : EventuallyPeriodic b) (m u : Nat) (hm : 0<m) :
    EventuallyPeriodic (sectionAt b m u) := by
  obtain ⟨H,p,positive,same⟩ := periodic
  have mult (k t : Nat) (later : H≤t) : b (t+p*k)=b t := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,same _ (by omega),ih]
  refine ⟨H,p,positive,?_⟩
  intro t ht
  have bound : t≤m*t := by
    have lim := Nat.mul_le_mul_right t (show 1≤m by omega)
    simpa only [Nat.one_mul] using lim
  change b (u+m*(t+p))=b (u+m*t)
  rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_comm m p]
  exact mult m (u+m*t) (by omega)

private theorem upstairs (b : Nat → Bool) (m q a : Nat) (hm : 0<m) (factor : q∣m)
    (live : ¬ EventuallyPeriodic (sectionAt b m a)) :
    ¬ EventuallyPeriodic (sectionAt b q (a%q)) := by
  intro terminal
  obtain ⟨k,e⟩ := factor
  have positive : 0<k := by
    by_cases zero : k=0
    · simp [zero] at e
      omega
    · omega
  have embed : sectionAt (sectionAt b q (a%q)) k (a/q)=sectionAt b m a := by
    funext t
    change b (a%q+q*(a/q+k*t))=b (a+m*t)
    rw [Nat.mul_add,←Nat.add_assoc,Nat.mod_add_div,←Nat.mul_assoc,←e]
  exact live (embed ▸ sub_periodic (sectionAt b q (a%q)) terminal k (a/q) positive)

private theorem remainders (a m q : Nat) (factor : q∣m) : (a%m)%q=a%q := by
  obtain ⟨k,e⟩ := factor
  calc
    (a%m)%q=(a%m+q*(k*(a/m)))%q := by rw [Nat.add_mul_mod_self_left]
    _=a%q := by rw [←Nat.mul_assoc,←e,Nat.mod_add_div]

private def radix (n : Nat) := n+1

private theorem stride_pos (n : Nat) : 0<stride radix n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (by unfold radix; omega)

private theorem factor (q : Nat) (pos : 0<q) : q∣stride radix q := by
  cases q with
  | zero => omega
  | succ q => exact ⟨stride radix q,Nat.mul_comm _ _⟩

/-- Every aperiodic Boolean sequence determines a compatible family of
residue classes whose arithmetic subsequences are all aperiodic. -/
theorem universal (b : Nat → Bool) (non : ¬ EventuallyPeriodic b) :
    ∃ r : Nat → Nat, (∀ q, 0<q → r q<q ∧ ¬ EventuallyPeriodic (sectionAt b q (r q))) ∧
      ∀ q m, 0<q → 0<m → q∣m → r m%q=r q := by
  obtain ⟨a,_,live,_,nested⟩ := coherent b non radix (fun i => by unfold radix; omega)
  let r (q : Nat) := a q%q
  refine ⟨r,?_,?_⟩
  · intro q hq
    exact ⟨Nat.mod_lt _ hq,upstairs b (stride radix q) q (a q) (stride_pos q) (factor q hq) (live q).2⟩
  · intro q m hq hm div
    have le := Nat.le_of_dvd hm div
    obtain ⟨j,ext⟩ := nested q (m-q)
    rw [show q+(m-q)=m by omega] at ext
    obtain ⟨k,base⟩ := factor q hq
    change (a m%m)%q=a q%q
    rw [remainders _ _ _ div,ext,base,Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- All refinements remain inside one fixed white phase of the proposed
center clock. On each refinement, recurrent eastern words have two actually
occurring continuations at every finite history length. -/
theorem physical (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (N p : Nat) (hp : 0<p) (clock : Repeats (fun t => s t 0) N p) :
    ∃ r : Nat, ∃ a : Nat → Nat, r<p ∧ (∀ k, s (N+(r+p*k)) 0=false) ∧
      (∀ q m, 0<q → 0<m → q∣m → a m%q=a q) ∧
      ∀ q, 0<q → a q<q ∧
        let e := fun k => s (N+(r+p*(a q+q*k))) 1
        (¬ EventuallyPeriodic e) ∧ ∀ d, ∃ w, w<2^(d+1) ∧ ∀ T (z : Bool),
          ∃ j, T≤j ∧ pack (fun i => e (j+i)) (d+1)=w ∧ e (j+(d+1))=z := by
  obtain ⟨r,hr,white,aper⟩ := aperiodic_white_phase s start update N p hp clock
  let east (k : Nat) := s (N+(r+p*k)) 1
  obtain ⟨a,all_,compat⟩ := universal east aper
  refine ⟨r,a,hr,white,compat,?_⟩
  intro q hq
  obtain ⟨bound,irregular⟩ := all_ q hq
  exact ⟨bound,irregular,recurrent_extensions _ irregular⟩

#print axioms universal
#print axioms physical
end W51.PhaseCongruence
