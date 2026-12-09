import Mathlib

namespace W163.CentralizationSlices

def br {R : Type*} [Ring R] (x y : R) : R := x*y-y*x

theorem br_mul {R : Type*} [Ring R] (p x y : R) :
    br p (x*y) = br p x * y + x * br p y := by
  unfold br
  noncomm_ring

theorem br_derivation {R : Type*} [Ring R] (p x y : R) :
    br p (br x y) = br (br p x) y + br x (br p y) := by
  unfold br
  noncomm_ring

theorem square_zero {R : Type*} [Ring R] (p x : R)
    (h₂ : ∀ a : R, a+a=0)
    (h : br p x * x = x * br p x) : br p (x*x) = 0 := by
  rw [br_mul, h, h₂]

theorem double_br {R : Type*} [Ring R] (p x : R)
    (h₂ : ∀ a : R, a+a=0) : br p (br p x) = br (p*p) x := by
  have hn : x*p*p = -(x*p*p) := by
    calc
      x*p*p = (x*p*p+x*p*p)-x*p*p := by abel
      _ = -(x*p*p) := by rw [h₂]; simp
  unfold br
  calc
    p*(p*x-x*p)-(p*x-x*p)*p =
        p*p*x+x*p*p-(p*x*p+p*x*p) := by noncomm_ring
    _ = p*p*x-x*p*p := by rw [h₂ (p*x*p), sub_zero, sub_eq_add_neg, ← hn]

theorem base_defect {R : Type*} [Ring R] (p x d : R)
    (h₂ : ∀ a : R, a+a=0)
    (h : br p x = d+x*x+x)
    (hd : br p d=0) (hx : br p x*x=x*br p x) :
    br (p*p+p) x=0 := by
  have hs := square_zero p x h₂ hx
  have ha (u v : R) : br p (u+v) = br p u + br p v := by
    unfold br
    noncomm_ring
  have hb : br p (br p x) = br p x := calc
    br p (br p x) = br p (d+x*x+x) := congrArg (br p) h
    _ = br p x := by rw [ha, ha, hd, hs, zero_add, zero_add]
  calc
    br (p*p+p) x = br (p*p) x + br p x := by
      unfold br
      noncomm_ring
    _ = br p (br p x) + br p x := by rw [double_br p x h₂]
    _ = 0 := by rw [hb, h₂]

theorem potentialBudget (d c d' c' t : ℕ)
    (hd : d' ≤ d) (hc : c' ≤ c)
    (h : d' + t ≤ d ∨ c' + t ≤ c) :
    d' + c' + t ≤ d+c := by omega

#print axioms br_mul
#print axioms br_derivation
#print axioms square_zero
#print axioms double_br
#print axioms base_defect
#print axioms potentialBudget

end W163.CentralizationSlices
