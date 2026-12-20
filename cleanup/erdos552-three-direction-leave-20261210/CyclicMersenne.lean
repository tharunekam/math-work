import Mathlib

namespace Erdos552.CyclicMersenne

variable {K : Type*} [Field K]

theorem ratio_injective {a z w : K} (ha : a ≠ 1)
    (hz : 1 + z ≠ 0) (hw : 1 + w ≠ 0)
    (h : (1 + a * z) / (1 + z) = (1 + a * w) / (1 + w)) :
    z = w := by
  have cross := (div_eq_div_iff hz hw).mp h
  have prod : (a - 1) * (z - w) = 0 := by
    linear_combination cross
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ha))

theorem ratio_ne_one {a z : K} (ha : a ≠ 1)
    (hz : 1 + z ≠ 0) (hn : z ≠ 0) :
    (1 + a * z) / (1 + z) ≠ 1 := by
  intro h
  have cross := (div_eq_iff hz).mp h
  have prod : (a - 1) * z = 0 := by
    linear_combination cross
  exact hn ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ha))

theorem ratio_ne_a {a z : K} (ha : a ≠ 1)
    (hz : 1 + z ≠ 0) :
    (1 + a * z) / (1 + z) ≠ a := by
  intro h
  have cross := (div_eq_iff hz).mp h
  apply ha
  linear_combination -cross

theorem ratio_ne_zero {a z : K} (hz : 1 + z ≠ 0)
    (hn : 1 + a * z ≠ 0) :
    (1 + a * z) / (1 + z) ≠ 0 := by
  exact div_ne_zero hn hz

end Erdos552.CyclicMersenne

#print axioms Erdos552.CyclicMersenne.ratio_injective
#print axioms Erdos552.CyclicMersenne.ratio_ne_one
#print axioms Erdos552.CyclicMersenne.ratio_ne_a
#print axioms Erdos552.CyclicMersenne.ratio_ne_zero
