prelude
import NewtonOrbit

namespace Rule30NewtonInterpolation

open Rule30NewtonOrbit (Span widen constant periodic_of_span)
open Rule30NewtonMasks (basis)

private theorem prior_zero (i t : Nat) (ht:t<i) : basis i t=false := by
  unfold basis
  have h : i &&& t≤t:=Nat.and_le_right
  exact decide_eq_false (by omega)

private theorem self (i : Nat) : basis i i=true := by simp [basis]

/-- Newton incidence masks interpolate any Boolean data on an initial segment. -/
theorem interpolate (f : Nat → Bool) (n : Nat) :
    ∃g,Span n g ∧ ∀t,t≤n → g t=f t := by
  induction n with
  | zero =>
    refine ⟨fun _=>f 0,constant 0 _,?_⟩
    intro t ht
    have z:t=0:=by omega
    exact congrArg f z.symm
  | succ n ih =>
    obtain ⟨g,sg,agree⟩:=ih
    have wide:=widen (Nat.le_succ n) sg
    by_cases eq:g (n+1)=f (n+1)
    · refine ⟨g,wide,?_⟩
      intro t ht
      by_cases top:t=n+1
      · subst t; exact eq
      · exact agree t (by omega)
    · refine ⟨fun t=>g t ^^ basis (n+1) t,Span.add wide (Span.bit _ (Nat.le_refl _)),?_⟩
      intro t ht
      change (g t ^^ basis (n+1) t)=f t
      by_cases top:t=n+1
      · subst t
        rw [self]
        cases a:g (n+1) <;> cases b:f (n+1) <;> simp_all
      · rw [prior_zero _ _ (by omega),Bool.xor_false,agree t (by omega)]

private theorem reduce (f : Nat → Bool) (p : Nat) (pos:0<p)
    (period : ∀t,f (t+p)=f t) (n : Nat) : f n = f (n%p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lt:n<p
    · rw [Nat.mod_eq_of_lt lt]
    · have back:n-p+p=n:=by omega
      have d:=ih (n-p) (by omega)
      have rem:(n-p)%p=n%p:=by
        calc (n-p)%p=((n-p)+p)%p := (Nat.add_mod_right _ _).symm
             _=n%p := congrArg (·%p) back
      exact ((congrArg f back).symm.trans (period (n-p))).trans
        (d.trans (congrArg f rem))

/-- Period 2^r alone places a sequence in degrees at most 2^r−1. -/
theorem periodic_span (f : Nat → Bool) (r : Nat) (per : ∀t,f (t+2^r)=f t) :
    Span (2^r-1) f := by
  obtain ⟨g,sg,same⟩:=interpolate f (2^r-1)
  have pos:=Nat.two_pow_pos r
  have pg:=periodic_of_span sg (r:=r) (by omega)
  apply sg.change
  intro t
  have less:=Nat.mod_lt t pos
  exact (reduce g _ pos pg t).trans
    ((same _ (by omega)).trans (reduce f _ pos per t).symm)

private theorem basis_power (r t : Nat) : basis (2^r) t=t.testBit r := by
  unfold basis
  cases b:t.testBit r with
  | false =>
    apply decide_eq_false
    intro eq
    have e:=congrArg (fun v : Nat=>v.testBit r) eq
    change (2^r &&& t).testBit r=(2^r:Nat).testBit r at e
    simp [Nat.testBit_and,b] at e
  | true =>
    apply decide_eq_true
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same:r=j
    · subst j; simp [Nat.testBit_and,b]
    · simp [Nat.testBit_and,same]

/-- Anti-period 2^r removes every upper coefficient other than the pure rth time digit. -/
theorem anti_span (f : Nat → Bool) (r : Nat) (anti : ∀t,f (t+2^r)= !f t) :
    Span (2^r) f := by
  let g (t : Nat):=f t ^^ t.testBit r
  have per (t : Nat) : g (t+2^r)=g t := by
    dsimp [g]
    rw [anti,Nat.add_comm t (2^r),Nat.testBit_two_pow_add_eq]
    cases f t <;> cases t.testBit r <;> rfl
  have sg:=widen (Nat.sub_le (2^r) 1) (periodic_span g r per)
  apply (Span.add sg (Span.bit (2^r) (Nat.le_refl _))).change
  intro t
  rw [basis_power]
  dsimp [g]
  cases f t <;> cases t.testBit r <;> rfl

end Rule30NewtonInterpolation
#print axioms Rule30NewtonInterpolation.interpolate
#print axioms Rule30NewtonInterpolation.periodic_span
#print axioms Rule30NewtonInterpolation.anti_span
