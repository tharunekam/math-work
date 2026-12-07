prelude
import Init.Omega
import PulseFringe
import PulseSpatialPeriods

namespace Rule30PulseObstruction
open Rule30PulseFringe (good words four west blocks fringe_for_all_blocks)
open Rule30PulseDiagonals (front leading center_word east_word recurrence first_row)
open Rule30CheckerPulse (checker)
open Rule30PulsePeriods (Period period_double)

private def beam (odd : Bool) (e c : Nat → Bool) : Nat → Bool
  | 0 => c 0
  | 1 => c 1 ^^ (if odd then c 0 else false)
  | r+2 => c (r+2) ^^ (if odd then c (r+1) && !(e r) else !(c (r+1)) && e r)

private theorem unxor : ∀ a b c : Bool, (a ^^ b)=c → b=(a ^^ c) := by decide

theorem backward (j i : Nat) :
    front j i = beam (checker ((j+1:Nat):Int)) (front (j+2)) (front (j+1)) i := by
  cases i with
  | zero => simp [beam,leading]
  | succ i =>
    cases i with
    | zero =>
      simp only [beam,leading]
      have h := unxor _ _ _ (first_row j)
      have idf (v : Bool) : (if v then true else false)=v := by cases v <;> rfl
      rw [idf]
      exact h
    | succ i => exact unxor _ _ _ (recurrence j i)

theorem bit_step (odd : Bool) (e c i : Nat) :
    (west odd e c).testBit i = beam odd e.testBit c.testBit i := by
  cases i with
  | zero => cases odd <;> simp [west,beam]
  | succ i =>
    cases i with
    | zero =>
      cases odd <;> simp [west,beam,Nat.testBit_shiftLeft]
    | succ i =>
      have h : 2 ≤ i+2 := by omega
      have h' : 1 ≤ i+2 := by omega
      have a : i+2-1=i+1 := by omega
      have b : i+2-2=i := by omega
      cases odd <;> cases h0 : c.testBit (i+2) <;> cases h1 : c.testBit (i+1) <;>
        cases h2 : e.testBit i <;> simp [beam,west,h,h',a,b,h0,h1,h2]

private theorem beam_congr {odd : Bool} {R : Nat} {e c e' c' : Nat → Bool}
    (he : ∀ i, i≤R → e i=e' i) (hc : ∀ i, i≤R → c i=c' i) (i : Nat) (bound : i≤R) :
    beam odd e c i=beam odd e' c' i := by
  cases i with
  | zero => exact hc 0 bound
  | succ i =>
    cases i with
    | zero => simp only [beam,hc 1 (by omega),hc 0 (by omega)]
    | succ i => simp only [beam,hc (i+2) (by omega),hc (i+1) (by omega),he i (by omega)]

private theorem initial_e (i : Nat) : (3:Nat).testBit i = front 1 i := by
  rw [east_word]
  exact Nat.testBit_two_pow_sub_one 2 i

private theorem initial_c (i : Nat) : (1:Nat).testBit i = front 0 i := by
  rw [center_word]
  have h := Nat.testBit_two_pow_sub_one 1 i
  simpa only [show i<1 ↔ i=0 by omega] using h

/-- If all first R diagonals really have common period P, the westward integer
registers can be read off the actual orbit on their first P steps through lag R. -/
theorem transport (P R : Nat) (heven : P%2=0)
    (periodic : ∀ i, i≤R → Period (fun j=>front j i) P) (k : Nat) (hk : k≤P) :
    (∀ i, i≤R → (words k).1.testBit i = front (P-k+1) i) ∧
    (∀ i, i≤R → (words k).2.testBit i = front (P-k) i) := by
  induction k with
  | zero =>
    constructor
    · intro i hi
      have p := periodic i hi 1
      change front (1+P) i=front 1 i at p
      change (3:Nat).testBit i = front (P-0+1) i
      rw [show P-0+1=1+P by omega,p]
      exact initial_e i
    · intro i hi
      have p := periodic i hi 0
      change front (0+P) i=front 0 i at p
      change (1:Nat).testBit i=front (P-0) i
      simpa only [Nat.sub_zero,Nat.zero_add] using (initial_c i).trans p.symm
  | succ k ih =>
    obtain ⟨e,c⟩ := ih (by omega)
    let j := P-(k+1)
    have east : P-k+1=j+2 := by dsimp [j]; omega
    have mid : P-k=j+1 := by dsimp [j]; omega
    have same : decide (k%2=1)=checker ((j+1:Nat):Int) := by
      by_cases odd : k%2=1
      · have ht : ((j+1:Nat):Int)%2=1 := by dsimp [j]; omega
        simp only [checker,odd,ht]
      · have ht : ((j+1:Nat):Int)%2≠1 := by dsimp [j]; omega
        simp only [checker,odd,ht]
    constructor
    · intro i hi
      change (words k).2.testBit i=front (j+1) i
      rw [←mid]
      exact c i hi
    · intro i hi
      change (west (decide (k%2=1)) (words k).1 (words k).2).testBit i=front j i
      rw [bit_step,same,backward j i]
      apply beam_congr (R:=R) _ _ i hi
      · intro u hu
        simpa only [east] using e u hu
      · intro u hu
        simpa only [mid] using c u hu

private theorem four_words (j : Nat) (even : j%2=0) : words (j+4)=four (words j).1 (words j).2 := by
  have a : (j+1)%2=1 := by omega
  have b : (j+2)%2=0 := by omega
  have c : (j+3)%2=1 := by omega
  simp only [words,four,even,a,b,c,decide_true,show decide ((0:Nat)=1)=false by decide]

private theorem indexed_blocks (m : Nat) : words (16+4*m)=blocks m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 16+4*(m+1)=(16+4*m)+4 by omega,four_words _ (by omega),ih]
    rfl

private theorem highest (m : Nat) : (words (16+4*m)).2.testBit (9+3*m)=true := by
  have pair := fringe_for_all_blocks m
  have bounds : 4 ≤ (blocks m).1 >>> (7+3*m) ∧ (blocks m).1 >>> (7+3*m)<8 ∧
      4 ≤ (blocks m).2 >>> (7+3*m) ∧ (blocks m).2 >>> (7+3*m)<8 := by
    simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp pair).1
  have little : ∀ v : Fin 8, 4≤v.val → v.val.testBit 2=true := by decide +kernel
  have h := little ⟨_,bounds.2.2.2⟩ bounds.2.2.1
  rw [indexed_blocks]
  simpa only [Nat.testBit_shiftRight,show 7+3*m+2=9+3*m by omega] using h

/-- The first 10+3m diagonals in the autonomous orbit cannot share spatial period 16+4m. -/
theorem finite_obstruction (m : Nat) :
    ¬ (∀ i, i≤9+3*m → Period (fun j=>front j i) (16+4*m)) := by
  intro h
  have identify := (transport (16+4*m) (9+3*m) (by omega) h _ (Nat.le_refl _)).2
    (9+3*m) (Nat.le_refl _)
  rw [Nat.sub_self,center_word,highest] at identify
  simp only [show ¬9+3*m=0 by omega,decide_false] at identify
  cases identify

/-- No positive integer is a common spatial period for the complete light-front record
of the one-defect checkerboard orbit. -/
theorem unbounded (P : Nat) (pos : 0<P) : ¬ (∀ i, Period (fun j=>front j i) P) := by
  intro h
  apply finite_obstruction (4*P-4)
  intro i _
  have h2 := period_double (h i)
  have h4 := period_double h2
  have h8 := period_double h4
  have h16 := period_double h8
  let q := P+P
  let s := q+q
  let t := s+s
  have eq : 16+4*(4*P-4)=t+t := by dsimp [t,s,q]; omega
  rw [eq]
  exact h16

end Rule30PulseObstruction
#print axioms Rule30PulseObstruction.backward
#print axioms Rule30PulseObstruction.bit_step
#print axioms Rule30PulseObstruction.transport
#print axioms Rule30PulseObstruction.finite_obstruction
#print axioms Rule30PulseObstruction.unbounded
