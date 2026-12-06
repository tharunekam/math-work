import Ruliology.CellularAutomata.Rule30GateTrapWords

/-! Block rigidity after entry into the published 16-column Rule 30 trap.
The kit's forbidden four-gap word 3553 occurs inside each late 5355-to-3555 switch.
No bound on the transient before trap entry or the start of the coding is assumed. -/
namespace W51.SponsorTrappedSelector

open Ruliology.CellularAutomata
open Rule30GateTrapWords (Reads gapWord)
open Rule30PeriodTwoSideways (u Psi not_finSupp_Psi_of_eventuallyPeriodic)

def switchWord := gapWord [5,5,3,5,5,3,5]

def slot (b : Bool) (r : Nat) := r==0 || r==8 || r==13 || r==(if b then 5 else 3)
def pulse (a : Nat → Bool) (j : Nat) := slot (a (j/18)) (j%18)
def Fits (R a : Nat → Bool) (S : Nat) := ∀ j, u R (S+j)=pulse a j

private def choice (prev : Bool) (n : Nat) := if n<18 then prev else decide (n<36)
private theorem local_table : ∀ prev : Bool, ∀ i : Fin 32,
    slot (choice prev (13+i.val)) ((13+i.val)%18)=switchWord.getD i.val false := by
  decide +kernel

theorem switch_word (a : Nat → Bool) (k : Nat) (pre : 1≤k)
    (on : a k=true) (off : a (k+1)=false) :
    Reads (pulse a) (18*k-5) switchWord := by
  intro i inside
  change i<32 at inside
  have pick : a ((18*k-5+i)/18)=choice (a (k-1)) (13+i) := by
    unfold choice
    by_cases before : 13+i<18
    · rw [ite_eq_left before,show (18*k-5+i)/18=k-1 by omega]
    · rw [ite_eq_right before]
      by_cases middle : 13+i<36
      · rw [decide_eq_true middle,show (18*k-5+i)/18=k by omega,on]
      · rw [decide_eq_false middle,show (18*k-5+i)/18=k+1 by omega,off]
  unfold pulse
  rw [pick,show (18*k-5+i)%18=(13+i)%18 by omega]
  exact local_table _ ⟨i,inside⟩

theorem switch_contains_3553 {v : Nat → Bool} {s : Nat} (h : Reads v s switchWord) :
    Reads v (s+10) (gapWord [3,5,5,3]) := by
  have sub := Rule30GateTrapWords.reads_take (Rule30GateTrapWords.reads_drop h 10) 17
  exact sub

theorem no_switch (R a : Nat → Bool) (S k t0 : Nat) (fits : Fits R a S) (pre : 1≤k)
    (odd : t0%2=1) (entered : Rule30GateTrap.win R t0 ∈ Rule30GateTrap.trap)
    (late : t0≤2*(S+(18*k-5)+10)+1) (on : a k=true) : a (k+1)=true := by
  cases next : a (k+1) with
  | true => rfl
  | false =>
    exfalso
    apply (Rule30GateTrapWords.gap_words_of_entry R odd entered _ late).2.2.2.1
    apply switch_contains_3553 (s:=S+(18*k-5))
    intro i small
    rw [Nat.add_assoc,fits]
    exact switch_word a k pre on next i small

theorem constant_tail (R a : Nat → Bool) (S t0 : Nat) (fits : Fits R a S)
    (odd : t0%2=1) (entered : Rule30GateTrap.win R t0 ∈ Rule30GateTrap.trap) :
    ∃ k b, ∀ j, k≤j → a j=b := by
  by_cases any : ∃ k, t0+1≤k ∧ a k=true
  · obtain ⟨k,positive,start⟩ := any
    refine ⟨k,true,fun j large => ?_⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
    induction d with
    | zero => exact start
    | succ d ih => exact no_switch R a S (k+d) t0 fits (by omega) odd entered (by omega) (ih (by omega))
  · refine ⟨t0+1,false,fun j positive => ?_⟩
    cases value : a j with
    | false => rfl
    | true => exact (any ⟨j,positive,value⟩).elim

theorem period_eighteen (R a : Nat → Bool) (S t0 : Nat) (fits : Fits R a S)
    (odd : t0%2=1) (entered : Rule30GateTrap.win R t0 ∈ Rule30GateTrap.trap) :
    ∃ T, ∀ t, T≤t → u R (t+18)=u R t := by
  obtain ⟨k,b,stable⟩ := constant_tail R a S t0 fits odd entered
  refine ⟨S+18*k,fun t late => ?_⟩
  let n := t-S
  have start : S+n=t := by dsimp only [n]; omega
  have bound : k≤n/18 := by dsimp only [n]; omega
  rw [←start, Nat.add_assoc, fits, fits]
  change slot (a ((n+18)/18)) ((n+18)%18)=slot (a (n/18)) (n%18)
  rw [show (n+18)/18=n/18+1 by omega,show (n+18)%18=n%18 by omega,
    stable _ (by omega),stable _ bound]

theorem excludes_finite_west (R a : Nat → Bool) (S t0 : Nat) (fits : Fits R a S)
    (odd : t0%2=1) (entered : Rule30GateTrap.win R t0 ∈ Rule30GateTrap.trap) :
    ¬Rule30ZeroBoundary.FinSupp (Psi R) := by
  obtain ⟨T,h⟩ := period_eighteen R a S t0 fits odd entered
  exact not_finSupp_Psi_of_eventuallyPeriodic R ⟨T,18,by decide,h⟩

theorem excludes_empty_finite_west (a : Nat → Bool) (S : Nat)
    (fits : Fits Rule30PeriodTwoSideways.empty a S) :
    ¬Rule30ZeroBoundary.FinSupp (Psi Rule30PeriodTwoSideways.empty) :=
  excludes_finite_west _ a S 293 fits (by decide) Rule30GateTrap.entry_empty

#print axioms excludes_empty_finite_west
#print axioms switch_contains_3553
#print axioms switch_word
#print axioms no_switch
#print axioms constant_tail
#print axioms period_eighteen
#print axioms excludes_finite_west
end W51.SponsorTrappedSelector
