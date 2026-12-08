import FourProgressionCoordinates

namespace Erdos132.FourShortRuler

open Erdos132.FourProgression (spoke)

def pin : Fin 4 → ℕ := ![0,1,2,4]

theorem unique_pair_sum : ∀ i j k l : Fin 4, i<j → k<l →
    pin i+pin j=pin k+pin l → i=k ∧ j=l := by
  decide +kernel

theorem four_spoke_constraints (x y : ℝ) :
    spoke x y 2-2*spoke x y 1+spoke x y 0=2 ∧
      spoke x y 4-4*spoke x y 1+3*spoke x y 0=12 := by
  unfold spoke
  constructor <;> ring

theorem recover_from_first_two (x y : ℝ) :
    2*x=1+spoke x y 0-spoke x y 1 := by
  unfold spoke
  ring

theorem unique_unsigned_site {x y z w : ℝ}
    (first : spoke x y 0=spoke z w 0) (second : spoke x y 1=spoke z w 1) :
    x=z ∧ y^2=w^2 := by
  have X : x=z := by
    linarith [recover_from_first_two x y,recover_from_first_two z w]
  subst z
  unfold spoke at first
  exact ⟨rfl,by linarith⟩

end Erdos132.FourShortRuler

#print axioms Erdos132.FourShortRuler.unique_pair_sum
#print axioms Erdos132.FourShortRuler.four_spoke_constraints
#print axioms Erdos132.FourShortRuler.recover_from_first_two
#print axioms Erdos132.FourShortRuler.unique_unsigned_site
