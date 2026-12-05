import W51WhitePhase
import W51QuadraticSampling

namespace W51.StrobedStrip

/-- Little-endian encoding of the first d entries of a Boolean sequence. -/
def pack (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | d+1 => (if x 0 then 1 else 0)+2*pack (fun i => x (i+1)) d

private theorem fits (d : Nat) (x : Nat → Bool) : pack x d<2^d := by
  induction d generalizing x with
  | zero => change 0<1; decide
  | succ d ih =>
    have bound := ih (fun i => x (i+1))
    rw [pack,Nat.pow_succ]
    cases x 0 <;> simp only [if_true,if_false,Bool.false_eq_true] <;> omega

private theorem first (d : Nat) (x : Nat → Bool) : (pack x (d+1)%2==1)=x 0 := by
  rw [pack,Nat.add_mul_mod_self_left]
  cases x 0 <;> rfl

/-- At a single clock phase, store d+1 actual eastern cells after the
specified number of full periods has elapsed. -/
def frame (s : Nat → Int → Bool) (N p r delay d t : Nat) : Nat :=
  pack (fun i => s (N+(r+p*(delay+t))) ((i+1 : Nat) : Int)) (d+1)

/-- The edges record full-period transitions of this actual trajectory
after the delay. Both endpoints of each edge were seen together. -/
def observed (x : Nat → Nat) (a b : Nat) : Prop :=
  ∃ t, x t=a ∧ x (t+1)=b

/-- A single white clock phase works at all widths and after every delay.
With d+1 eastern cells, the actual observed period-step graph can splice
all infinite binary signals with sampling interval strictly less than
twice the square of 2^(d+1), measured in periods of the center clock. -/
theorem white_phase_strip (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (N p : Nat) (hp : 0<p) (center : W51.GateLanguage.Repeats (fun t => s t 0) N p) :
    ∃ r, r<p ∧ (∀ j, s (N+(r+p*j)) 0=false) ∧
      (¬ W51.GateLanguage.EventuallyPeriodic (fun j => s (N+(r+p*j)) 1)) ∧
      ∀ d delay : Nat, ∃ v L k,
        L<2*(2^(d+1)*2^(d+1)) ∧ k<L ∧ ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
        y 0=v ∧ (∀ t, y t<2^(d+1)) ∧
        (∀ t, observed (frame s N p r delay d) (y t) (y (t+1))) ∧
        ∀ j, (y (j*L+k)%2==1)=bits j := by
  obtain ⟨r,small,white,non⟩ := W51.GateLanguage.aperiodic_white_phase s start update N p hp center
  refine ⟨r,small,white,non,fun d delay => ?_⟩
  let x := frame s N p r delay d
  let head := fun z : Nat => z%2==1
  have bound (t : Nat) : x t<2^(d+1) := fits _ _
  have actual (t : Nat) : observed x (x t) (x (t+1)) := ⟨t,rfl,rfl⟩
  have read (t : Nat) : head (x t)=s (N+(r+p*(delay+t))) 1 := first _ _
  apply W51.FiniteGateGraph.quadratic_samples (2^(d+1)) (observed x) head x bound actual
  intro T q hq
  apply Classical.byContradiction
  intro missing
  apply non
  refine ⟨delay+T,q,hq,?_⟩
  intro j hj
  have lo : delay+(j-delay)=j := by omega
  have hi : delay+(j-delay+q)=j+q := by omega
  calc
    _ = head (x (j-delay+q)) := by rw [read,hi]
    _ = head (x (j-delay)) := Classical.byContradiction (fun bad => missing ⟨j-delay,by omega,bad⟩)
    _ = _ := by rw [read,lo]

#print axioms white_phase_strip
end W51.StrobedStrip
