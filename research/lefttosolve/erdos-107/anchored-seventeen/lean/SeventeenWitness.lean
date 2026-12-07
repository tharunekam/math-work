import AnchorParity
import PlanarHexagon

/-! The normalized three-sign case supplies the actual ten anchored parity tests
from the registered seventeen-point reduction on its exact finite domain. -/

namespace E107Joint

open E107Geometry

theorem anchored_witness_of_three_shifted_signs (g : Coloring 17) (hp : Packet g)
    (apex : ∀ b c, 0 < b → b < c → g 0 b c = true)
    (first : g 7 8 9 = true) (second : g 7 8 10 = false) (third : g 5 6 7 = true) :
    ∃ S : Finset (Fin 17), S.card = 6 ∧ ∃ v ∈ S, (∀ a ∈ S, v ≤ a) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, v < a → a < b → b < c →
        (((g v a b).xor (g v a c)).xor (g v b c)).xor (g a b c) = false := by
  have six := convex_six_of_apex_three_signs (Fin.succOrderEmb 16) hp
    (v := 0) (fun i => Fin.succ_pos i) apex first second third
  exact (exists_convex_iff_anchored hp (by decide : 0 < 6)).mp six

end E107Joint

#print axioms E107Joint.anchored_witness_of_three_shifted_signs
