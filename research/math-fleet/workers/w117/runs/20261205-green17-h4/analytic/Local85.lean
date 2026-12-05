import Local73

/-! Finset versions of the checked 85-cell and global density bounds. -/

namespace Green17TwoRows
open Green17Dyadic Green17FourBlocks

theorem six_in_85 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (s : Nat) (lim : s+85 ≤ 278) : 6 ≤ (localRed r s 85).card :=
  Green17Cardinality.six_in_85 r hr hb s lim

theorem nineteen_before_272 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    19 ≤ (localRed r 0 272).card :=
  Green17Cardinality.nineteen_before_272 r hr hb

theorem nineteen (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    19 ≤ (redPoints r).card :=
  Nat.le_trans (by decide : 19 ≤ 20) (Green17Cardinality.twenty r hr hb)

theorem twenty_of_late_red (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (k : Fin 278) (_hpos : 272 ≤ k.val) (_hk : r k = true) : 20 ≤ (redPoints r).card :=
  Green17Cardinality.twenty r hr hb

#print axioms six_in_85
#print axioms nineteen_before_272
#print axioms twenty_of_late_red
end Green17TwoRows
