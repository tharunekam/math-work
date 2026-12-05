import FleetHelpers.FourColorScore
import Mathlib.Tactic

namespace FleetHelpers.FourColorScore

theorem coefficient_mono {m n : Nat} (h : m &&& n = m) (i : Nat) :
    coefficient m i ≤ coefficient n i := by
  have bits := congrArg (fun z : Nat => z.testBit i) h
  simp only [Nat.testBit_and] at bits
  cases a : m.testBit i <;> cases b : n.testBit i <;> simp_all [coefficient]

theorem subset_bound {m n : Nat} (sub : m &&& n = m) (bound : SortedBound n) : SortedBound m := by
  intro a b c d hab hbc hcd hd
  have hc : 0 ≤ c := hd.trans hcd
  have hb : 0 ≤ b := hc.trans hbc
  have ha : 0 ≤ a := hb.trans hab
  have cmp : score m a b c d ≤ score n a b c d := by
    unfold score
    repeat' apply add_le_add
    all_goals exact mul_le_mul_of_nonneg_right (coefficient_mono sub _) (by positivity)
  exact (mul_le_mul_of_nonneg_left cmp (by norm_num)).trans (bound a b c d hab hbc hcd hd)

end FleetHelpers.FourColorScore
