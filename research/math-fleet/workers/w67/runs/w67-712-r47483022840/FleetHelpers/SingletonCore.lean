import Mathlib

namespace FleetHelpers.SingletonCore

theorem two_by_two (a b c d : Bool)
    (ha : a = true ∨ b = true) (hb : c = true ∨ d = true)
    (hc : ¬(a = true ∧ c = true)) (hd : ¬(b = true ∧ d = true)) :
    (a = true ∧ b = false ∧ c = false ∧ d = true) ∨
    (a = false ∧ b = true ∧ c = true ∧ d = false) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem joint_budget (k v g mass : ℝ) (hv : k/2-6/11 ≤ v)
    (hg : v ≤ 2*g) (hm : g = k-mass) : mass ≤ 3*k/4+3/11 := by linarith

theorem two_exceptions (k v x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 6/11)
    (hv : (k-2)/2+(1-x)+(1-y) ≤ v) : k/2-6/11 ≤ v := by linarith

end FleetHelpers.SingletonCore
