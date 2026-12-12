import Mathlib

namespace Erdos552

theorem two_hole_clean_endpoint (a b c : ℤ)
    (ha : a = 1) (hb : 0 ≤ b) (hc : c = 0)
    (hcomm : a + b = c) : False := by omega

theorem two_hole_dirty_path (x ends interior n : ℤ)
    (hx : 1 ≤ x) (he : ends ≤ 4)
    (hi : interior ≤ 4*(x-1)) (hn : n = x + ends + interior) :
    n ≤ 5*x := by omega

theorem two_hole_assignment_injective {K P V : Type*}
    (f : K → P) (w : K → V) (g : P → V)
    (hw : Function.Injective w) (h : ∀ k, w k = g (f k)) :
    Function.Injective f := by
  intro a b hab
  apply hw
  rw [h a, h b, hab]

theorem two_hole_clean_component_budget (n x p c p0 rest : ℤ)
    (hp : p0 + c ≤ p) (hr : rest ≤ 5*(x-2*c))
    (hn : n = 8*c + 2*p0 + rest) :
    n + 4*c ≤ 5*x + 2*p := by omega

theorem two_hole_exact_mark_budget (d x p l : ℤ)
    (hl : l = 0 ∨ l = 1)
    (hp : p = d + 1 - l) (hx : x ≤ 2*d)
    (hcommon : l = 0 → x ≤ 2*d-1) :
    5*x + 2*p ≤ 12*d := by
  rcases hl with h | h
  · have h' := hcommon h
    omega
  · omega

theorem two_hole_large_packing_impossible (d c : ℤ)
    (hd : 13 ≤ d) (hc : 0 ≤ c) (h : d*d+4*c ≤ 12*d) : False := by
  have hh : 0 ≤ d*(d-13) := mul_nonneg (by omega) (by omega)
  nlinarith

theorem two_hole_twelve_equality (x p c p0 l rest : ℤ)
    (hc : 0 ≤ c) (hp : p = 13-l) (hpc : p0+c ≤ p)
    (hx : x ≤ 24) (hl : l = 0 ∨ l = 1)
    (hcommon : l = 0 → x ≤ 23)
    (hr : rest ≤ 5*(x-2*c)) (hn : 144 = 8*c+2*p0+rest) :
    c = 0 ∧ l = 1 ∧ x = 24 ∧ p0 = 12 ∧ p = 12 ∧ rest = 120 := by
  rcases hl with h | h
  · have h' := hcommon h
    omega
  · omega

end Erdos552

#print axioms Erdos552.two_hole_clean_endpoint
#print axioms Erdos552.two_hole_dirty_path
#print axioms Erdos552.two_hole_assignment_injective
#print axioms Erdos552.two_hole_clean_component_budget
#print axioms Erdos552.two_hole_exact_mark_budget
#print axioms Erdos552.two_hole_large_packing_impossible
#print axioms Erdos552.two_hole_twelve_equality
