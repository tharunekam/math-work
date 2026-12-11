import Mathlib

namespace Erdos552

theorem two_hole_clean_step (x y : ℤ)
    (hx : 0 ≤ x) (hy : y ≤ 1) (h : 1 + x = y) :
    x = 0 ∧ y = 1 := by omega

theorem two_hole_clean_run_obstruction {V : Type*} (A : V → V → ℤ)
    (p a b c e f g : V)
    (hn : ∀ i j, 0 ≤ A i j)
    (hu : ∀ i j, A i j ≤ 1)
    (hab : A a b = 1) (hce : A c e = 1) (hfg : A f g = 1)
    (hbc : A b c = 0) (hef : A e f = 0)
    (hs : A b f = A f b)
    (h1 : A a b + A a e = A p c + A b c)
    (h2 : A c e + A c g = A b f + A e f)
    (h3 : A a e + A a g = A p f + A b f)
    (hrect : A a b + A a g + A f b + A f g ≤ 3) :
    False := by
  have hfirst : A a e = 0 ∧ A p c = 1 := by
    apply two_hole_clean_step _ _ (hn a e) (hu p c)
    omega
  have hsecond : A c g = 0 ∧ A b f = 1 := by
    apply two_hole_clean_step _ _ (hn c g) (hu b f)
    omega
  have hnonneg := hn p f
  have hupper := hu a g
  omega

theorem two_hole_surplus_cancellation (d e s : ℤ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ e) :
    s * (d + s - e) - (d - 1) * s - e * s = 0 := by
  rcases (show s = 0 ∨ s = 1 by omega) with h | h
  · simp [h]
  · have he : e = 1 := by omega
    rw [h, he]
    ring

theorem two_hole_path_ledger (d e s t l : ℤ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ e)
    (ht0 : 0 ≤ t) (ht1 : t ≤ e) :
    (d + 1 - (d - 1) * s - e * t) +
    (d + 1 - (d - 1) * t - e * s) -
    2 * l + s * (d + s - e) + t * (d + t - e) =
    2 * (d + 1 - l) := by
  have h₁ := two_hole_surplus_cancellation d e s he0 he1 hs0 hs1
  have h₂ := two_hole_surplus_cancellation d e t he0 he1 ht0 ht1
  linarith

theorem two_hole_concentration_budget (d x p l n : ℤ)
    (hx : x ≤ 2 * d) (hp : p = d + 1 - l) (hl : 0 ≤ l)
    (hn : n ≤ 6 * x + 7 * p) :
    n ≤ 19 * d + 7 := by omega

end Erdos552

#print axioms Erdos552.two_hole_clean_step
#print axioms Erdos552.two_hole_clean_run_obstruction
#print axioms Erdos552.two_hole_surplus_cancellation
#print axioms Erdos552.two_hole_path_ledger
#print axioms Erdos552.two_hole_concentration_budget
