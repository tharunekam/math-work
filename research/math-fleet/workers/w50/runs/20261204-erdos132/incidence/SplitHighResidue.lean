import Mathlib
namespace Erdos132.SplitHighResidue

/-- Exact chord identity after clearing two unit denominators.
The directed equal-product steps have normalized coordinates (x,b) and (y,d)
and split gap represented by M. No inversion or residue-field assumption is needed. -/
theorem cleared_chord {R : Type*} [CommRing R]
    (M x b y d D W : R) (h₁ : x*b=D) (h₂ : y*d=D)
    (hW : W=(x-M*y)*(M*b-d)) :
    W*x*y=D*(2*M*x*y-M^2*y^2-x^2) := by
  rw [hW]
  calc
    (x-M*y)*(M*b-d)*x*y =
        (x*b)*(M*x*y-M^2*y^2)+(y*d)*(M*x*y-x^2) := by ring
    _ = D*(2*M*x*y-M^2*y^2-x^2) := by rw [h₁,h₂]; ring

theorem residue_chord (q : ℕ) (M x b y d D W : ℤ)
    (h₁ : x*b=D) (h₂ : y*d=D) (hW : W=(x-M*y)*(M*b-d)) :
    (W : ZMod q)*(x : ZMod q)*(y : ZMod q) =
       (D : ZMod q)*(2*(M : ZMod q)*(x : ZMod q)*(y : ZMod q)-
        (M : ZMod q)^2*(y : ZMod q)^2-(x : ZMod q)^2) := by
  have hh := congrArg (fun z : ℤ => (z : ZMod q))
    (cleared_chord M x b y d D W h₁ h₂ hW)
  push_cast at hh
  exact hh

end Erdos132.SplitHighResidue
#print axioms Erdos132.SplitHighResidue.cleared_chord
#print axioms Erdos132.SplitHighResidue.residue_chord
