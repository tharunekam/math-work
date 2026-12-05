import OuterCore
import allLocal102

/-! The verified finite search supplies the 102-cell theorem used in both windows. -/

namespace Green17Lower102
open Green17Band85 Green17Local

theorem eight (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (inside : s+102 ≤ 278) : Packet r s 102 8 :=
  eight_from eight_in_102 r hr hb s inside

theorem twenty_one (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) : Packet r 0 277 21 :=
  twenty_one_from eight_in_102 r hr hb

#print axioms eight
#print axioms twenty_one
end Green17Lower102
