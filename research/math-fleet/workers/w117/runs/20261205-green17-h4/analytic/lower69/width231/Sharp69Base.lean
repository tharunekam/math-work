import Init
import PrefixSemantics

/-! A verified finite test for constructive lower witnesses to the four extension thresholds. -/
namespace Green17Sharp69

def redOK (f : Nat → Bool) (n : Nat) := (List.range n).all fun j =>
  (List.range (n-2*(j+1))).all fun a => !(f a && f (a+(j+1)) && f (a+2*(j+1)))

def blueOK (f : Nat → Bool) (n : Nat) := (List.range n).all fun j =>
  (List.range (n-16*(j+1))).all fun a => (List.range 17).any fun i => f (a+i*(j+1))

theorem red_sound (f : Nat → Bool) (n : Nat) (h : redOK f n=true) (a d : Nat)
    (pos : 0<d) (fit : a+2*d<n) (x : f a=true) (y : f (a+d)=true) (z : f (a+2*d)=true) : False := by
  have one := List.all_eq_true.mp h (d-1) (List.mem_range.mpr (by omega))
  rw [show d-1+1=d by omega] at one
  have v := List.all_eq_true.mp one a (List.mem_range.mpr (by omega))
  simp only [x,y,z] at v
  contradiction

theorem blue_sound (f : Nat → Bool) (n : Nat) (h : blueOK f n=true) (a d : Nat)
    (pos : 0<d) (fit : a+16*d<n) : ∃ i : Nat, i<17 ∧ f (a+i*d)=true := by
  have one := List.all_eq_true.mp h (d-1) (List.mem_range.mpr (by omega))
  rw [show d-1+1=d by omega] at one
  have v := List.all_eq_true.mp one a (List.mem_range.mpr (by omega))
  obtain ⟨i,mem,bit⟩ := List.any_eq_true.mp v
  exact ⟨i,List.mem_range.mp mem,bit⟩

#print axioms red_sound
#print axioms blue_sound
end Green17Sharp69
