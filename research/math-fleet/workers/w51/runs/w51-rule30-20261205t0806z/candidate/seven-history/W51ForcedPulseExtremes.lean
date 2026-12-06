import W51ForcedPacked

/-! Sharp finite examples in Hee-San's isolated-driver western half.
Integer 66 at the pulse phase 15 modulo 31 has its first witness
at 449. Integer 1460 at phase 16 modulo 21 has its first witness
on the twentieth sampled pulse, at 415. -/
namespace W51.ForcedPulseExtremes
open W51.ForcedHalf W51.ForcedPacked

def pulse (p a t : Nat) := decide (t%p=a)

private theorem isolated {p a t : Nat} (two : 2≤p) (phase : a<p)
    (on : pulse p a t=true) : pulse p a (t+1)=false := by
  have residue : t%p=a := of_decide_eq_true on
  apply decide_eq_false
  rw [Nat.add_mod,residue,Nat.mod_eq_of_lt (show 1<p by omega)]
  by_cases lower : a+1<p
  · rw [Nat.mod_eq_of_lt lower]
    omega
  · rw [show a+1=p by omega,Nat.mod_self]
    omega

theorem parameters (p a n K : Nat) (two : 2≤p) (phase : a<p) (size : n<2^K) :
    (∀ t, pulse p a (t+p)=pulse p a t) ∧ pulse p a a=true ∧
    (∀ t, pulse p a t=true → pulse p a (t+1)=false) ∧
    Evolves (pulse p a) (cells (pulse p a) n) ∧
    ∀ j, K≤j → cells (pulse p a) n 0 j=false := by
  refine ⟨fun t => by simp only [pulse,Nat.add_mod_right],?_,fun _ => isolated two phase,
    physical (pulse p a) n,?_⟩
  · exact decide_eq_true (Nat.mod_eq_of_lt phase)
  · intro j high
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size (Nat.pow_le_pow_of_le (by decide) high))

def Samples (p a n q : Nat) : Prop :=
  let bits := scan (pulse p a) (a+q*p+1) 0 n
  (∀ i : Fin q, bits.testBit (a+i.val*p)=true) ∧ bits.testBit (a+q*p)=false

def Earliest (p a n d : Nat) : Prop :=
  (∀ t, t<d → pulse p a t=true → cells (pulse p a) n t 0≠pulse p a (t+1)) ∧
  pulse p a d=true ∧ cells (pulse p a) n d 0=pulse p a (d+1)

private theorem first_of_samples {p a n q : Nat} (two : 2≤p) (phase : a<p)
    (cert : Samples p a n q) : Earliest p a n (a+q*p) := by
  have atEnd : pulse p a (a+q*p)=true := by
    apply decide_eq_true
    rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt phase]
  refine ⟨?_,atEnd,?_⟩
  · intro t early on
    have low : t%p=a := of_decide_eq_true on
    have rebuild := Nat.mod_add_div t p
    have time : a+(t/p)*p=t := by rw [Nat.mul_comm (t/p) p]; omega
    have bound : t/p<q := by
      apply Decidable.by_contra
      intro large
      have monotone := Nat.mul_le_mul_right p (show q≤t/p by omega)
      omega
    have bit := cert.1 ⟨t/p,bound⟩
    change (scan (pulse p a) (a+q*p+1) 0 n).testBit (a+(t/p)*p)=true at bit
    rw [time,scan_value _ _ _ _ (by omega)] at bit
    rw [bit,isolated two phase on]
    decide
  · have off := cert.2
    rw [scan_value _ _ _ _ (by omega)] at off
    exact off.trans (isolated two phase atEnd).symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h31 : Samples 31 15 66 14 := by
  unfold Samples
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h21 : Samples 21 16 1460 19 := by
  unfold Samples
  decide +kernel

theorem first_449 : Earliest 31 15 66 449 :=
  first_of_samples (by decide) (by decide) h31

theorem first_415 : Earliest 21 16 1460 415 :=
  first_of_samples (by decide) (by decide) h21

#print axioms parameters
#print axioms first_449
#print axioms first_415
end W51.ForcedPulseExtremes
