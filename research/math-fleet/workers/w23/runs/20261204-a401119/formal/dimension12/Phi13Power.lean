import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Phi13Word
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

/-- Composition step for a short, explicitly checked powering chain. -/
theorem phi13_pow_step (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11)
    (u a b c p q : ℕ) (hp : (phi13WordVal ι ζ u)^p=phi13WordVal ι ζ a)
    (hq : (phi13WordVal ι ζ u)^q=phi13WordVal ι ζ b)
    (hm : ∀ i : Fin 12, phi13Decode c i=phi13Mul (phi13Decode a) (phi13Decode b) i) :
    (phi13WordVal ι ζ u)^(p+q)=phi13WordVal ι ζ c := by
  rw [pow_add,hp,hq]
  exact phi13_mul_words ι ζ hζ a b c hm

end MathFleet.W23.A401119
