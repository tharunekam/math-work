import W51WaveHorizon

/-! Convert full-black spatial shield times into temporal synchronization
after a black-to-white transition. The switch is invisible strictly
before its right-going light ray and reverses the cell on that ray. -/

namespace W51.ShieldLightRay
open W51.WaveHorizon

def black (initial : Nat → Bool) : Nat → Nat → Bool
  | 0,0 => true
  | 0,p+1 => initial (p+1)
  | _t+1,0 => true
  | t+1,p+1 => xor (black initial t p) (black initial t (p+1) || black initial t (p+2))

theorem black_zero (f : Nat → Bool) (t : Nat) : black f t 0=true := by cases t <;> rfl

theorem black_step (f : Nat → Bool) : Step (black f) := by intro t p; rfl

theorem before (u : Nat → Nat → Bool) (hu : Step u) (r : Nat)
    (wall : ∀ t, t<r → u t 0=true) (t p : Nat) (early : t<r+p) :
    u t p=black (u 0) t p := by
  induction t generalizing p with
  | zero =>
    cases p with
    | zero => exact wall 0 (by omega)
    | succ p => rfl
  | succ t ih =>
    cases p with
    | zero => exact (wall (t+1) (by omega)).trans (black_zero _ _).symm
    | succ p => rw [hu,black_step (u 0),ih p (by omega),ih (p+1) (by omega),ih (p+2) (by omega)]

private theorem flip (a b : Bool) : xor (!a) b = !(xor a b) := by cases a <;> cases b <;> rfl

theorem on_ray (u : Nat → Nat → Bool) (hu : Step u) (r : Nat)
    (wall : ∀ t, t<r → u t 0=true) (off : u r 0=false) (p : Nat) :
    u (r+p) p=!(black (u 0) (r+p) p) := by
  induction p with
  | zero => simp only [Nat.add_zero,off,black_zero] <;> rfl
  | succ p ih =>
    rw [show r+(p+1)=r+p+1 by omega,hu,black_step (u 0),ih,
      before u hu r wall (r+p) (p+1) (by omega),before u hu r wall (r+p) (p+2) (by omega),flip]

def later (u : Nat → Nat → Bool) (r : Nat) (t p : Nat) := u (r+t) p

theorem later_step (u : Nat → Nat → Bool) (r : Nat) (hu : Step u) : Step (later u r) := by
  intro t p
  simpa only [later,Nat.add_assoc] using hu (r+t) p

/-- Only the counterfactual black diagram at the three listed ages is
needed. No hypothesis on the actual post-release driver is imposed. -/
theorem pulse_of_shield (u : Nat → Nat → Bool) (hu : Step u) (r k deadline : Nat)
    (wall : ∀ t, t<r → u t 0=true) (off : u r 0=false)
    (shield : ∀ t, deadline≤t →
      black (u 0) t (2*k+1)=false ∧ black (u 0) t (2*k+2)=true)
    (ready : deadline≤r+2*k) : Pulse (later u r) k := by
  have a := shield (r+2*k) ready
  have b := shield (r+(2*k+1)) (by omega)
  have c := shield (r+(2*k+2)) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · exact (before u hu r wall (r+2*k) (2*k+1) (by omega)).trans a.1
  · exact (before u hu r wall (r+2*k) (2*k+2) (by omega)).trans a.2
  · exact (before u hu r wall (r+(2*k+1)) (2*k+2) (by omega)).trans b.2
  · change u (r+(2*k+2)) (2*k+2)=false
    rw [on_ray u hu r wall off,c.2] <;> rfl

#print axioms black_zero
#print axioms black_step
#print axioms before
#print axioms on_ray
#print axioms later_step
#print axioms pulse_of_shield
end W51.ShieldLightRay
