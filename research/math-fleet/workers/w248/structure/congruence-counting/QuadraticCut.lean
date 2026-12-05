import Lean
open Lean Grind

namespace MO515077.QuadraticCut

def norm (u v : Int) : Int := u^2+3*u*v-v^2

theorem commuting_shape (a b c d : Int)
    (h₁ : 10*a+3*c=10*a+3*b) (h₂ : 10*b+3*d=3*a+b) :
    c=b ∧ a=d+3*b := by omega

theorem centralizer_det (a b c d : Int)
    (h₁ : 10*a+3*c=10*a+3*b) (h₂ : 10*b+3*d=3*a+b) :
    a*d-b*c=norm d b := by
  obtain ⟨hc, ha⟩ := commuting_shape a b c d h₁ h₂
  rw [hc, ha]
  unfold norm
  grind

theorem norm_multiplicative (u v x y : Int) :
    norm (u*x+v*y) (u*y+v*x+3*v*y) = norm u v * norm x y := by
  unfold norm
  grind

theorem norm_mod_two : ∀ u v : Fin 2,
    u^2+u*v-v^2=0 ↔ u=0 ∧ v=0 := by decide

theorem cut_entries (n p q r s a b c d e f g h : Int)
    (h₁ : a=n*e) (h₂ : b=n*f) (h₃ : c=n*g) (h₄ : d=n*h) :
    p*a+q*c=n*(p*e+q*g) ∧ p*b+q*d=n*(p*f+q*h) ∧
    r*a+s*c=n*(r*e+s*g) ∧ r*b+s*d=n*(r*f+s*h) := by
  rw [h₁,h₂,h₃,h₄]
  exact ⟨by grind, by grind, by grind, by grind⟩

theorem length_envelope (d : Nat) :
    280*d+(42*d+2)*(d+80)=2*(21*d^2+1821*d+80) ∧
    21*d^2+1820*d+80 ≤ 21*(d+44)^2 := by
  constructor
  · grind
  · have he : 21*(d+44)^2 = 21*d^2+1848*d+40656 := by grind
    rw [he]
    omega

end MO515077.QuadraticCut

#print axioms MO515077.QuadraticCut.centralizer_det
#print axioms MO515077.QuadraticCut.norm_multiplicative
#print axioms MO515077.QuadraticCut.norm_mod_two
#print axioms MO515077.QuadraticCut.cut_entries
#print axioms MO515077.QuadraticCut.length_envelope
