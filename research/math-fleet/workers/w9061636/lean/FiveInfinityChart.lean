import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

open Polynomial

namespace BealCM.FiveFibre

def affineEquation {k : Type*} [CommRing k] (c x y : k) : Prop := y^2=x^5-x+c
def infinityEquation {k : Type*} [CommRing k] (c t s : k) : Prop := s^2=t-t^5+c*t^6

/-- The two affine charts for the odd hyperelliptic cover glue by t=1/x,
s=y/x³. Their complement on the second chart has one geometric point. -/
theorem two_charts {k : Type*} [Field k] (c x y : k) (hx : x≠0) :
    affineEquation c x y ↔ infinityEquation c x⁻¹ (y/x^3) := by
  unfold affineEquation infinityEquation
  constructor <;> intro h
  · field_simp [hx]
    linear_combination h
  · field_simp [hx] at h
    linear_combination h

theorem only_infinity {k : Type*} [Field k] (c s : k) :
    infinityEquation c 0 s ↔ s=0 := by simp [infinityEquation]

theorem reciprocal_chart_inverse {k : Type*} [Field k] (x y : k) (hx : x≠0) :
    (x⁻¹)⁻¹=x ∧ (y/x^3)/(x⁻¹)^3=y := by
  constructor <;> field_simp [hx]

/-- The second chart has a simple partial derivative in t at (0,0), and
its defining relation expresses t as a unit times s² in that local ring. -/
theorem infinity_relation {R : Type*} [CommRing R] (c t s : R) (hh : infinityEquation c t s) :
    s^2=t*(1+t^4*(c*t-1)) := by
  unfold infinityEquation at hh
  linear_combination hh

theorem infinity_simple_root {k : Type*} [Field k] (c : k) :
    Polynomial.eval 0 (Polynomial.derivative ((Polynomial.X:k[X])-Polynomial.X^5+
       Polynomial.C c*Polynomial.X^6))=1 := by simp

/-- In any chart valuation normalized by v(s)=1, with t in the maximal
ideal and c integral, v(t)=2. -/
theorem infinity_ramification {k : Type*} [Field k] (ν : AddValuation k (WithTop ℤ))
    (c t s : k) (hc : 0≤ν c) (ht : 0<ν t) (hs : ν s=1) (hh : infinityEquation c t s) :
    ν t=2 := by
  have hct : 0≤ν (c*t) := by rw [ν.map_mul]; exact add_nonneg hc ht.le
  have hn : 0≤ν (c*t-1) := ν.map_le_sub hct (by simp)
  have hpow : 0<ν (t^4) := by rw [ν.map_pow]; exact nsmul_pos ht (by decide)
  have hprod : 0<ν (t^4*(c*t-1)) := by rw [ν.map_mul]; exact add_pos_of_pos_of_nonneg hpow hn
  have hu : ν (1+t^4*(c*t-1))=0 := by
    rw [ν.map_add_eq_of_lt_left (by simpa using hprod),ν.map_one]
  have hv := congrArg ν (infinity_relation c t s hh)
  rw [ν.map_pow,ν.map_mul,hs,hu,add_zero] at hv
  simpa using hv.symm

/-- On the shared function field, the pole orders of x and y at the
unique infinity are respectively two and five. -/
theorem infinity_pole_orders {k : Type*} [Field k] (ν : AddValuation k (WithTop ℤ))
    (c x y t s : k) (hc : 0≤ν c) (ht : 0<ν t) (hs : ν s=1) (hh : infinityEquation c t s)
    (hxt : x*t=1) (hyt : y*t^3=s) : ν x=((-2:ℤ):WithTop ℤ) ∧ ν y=((-5:ℤ):WithTop ℤ) := by
  have ht₂ := infinity_ramification ν c t s hc ht hs hh
  have hx := congrArg ν hxt
  have hy := congrArg ν hyt
  rw [ν.map_mul,ht₂,ν.map_one] at hx
  rw [ν.map_mul,ν.map_pow,ht₂,hs] at hy
  have nx : ν x≠⊤ := by intro h; simp [h] at hx
  have ny : ν y≠⊤ := by intro h; simp [h] at hy
  let a := (ν x).untop nx
  let b := (ν y).untop ny
  have ha : (a:WithTop ℤ)=ν x := WithTop.coe_untop _ _
  have hb : (b:WithTop ℤ)=ν y := WithTop.coe_untop _ _
  have six : (3:ℕ) • (2:WithTop ℤ)=6 := by decide
  rw [six] at hy
  have hxa : a+2=0 := WithTop.coe_injective (by
    change (a:WithTop ℤ)+2=0
    rwa [ha])
  have hyb : b+6=1 := WithTop.coe_injective (by
    change (b:WithTop ℤ)+6=1
    rwa [hb])
  exact ⟨ha.symm.trans (congrArg (fun n:ℤ=>(n:WithTop ℤ)) (show a= -2 by omega)),
    hb.symm.trans (congrArg (fun n:ℤ=>(n:WithTop ℤ)) (show b= -5 by omega))⟩

#print axioms two_charts
#print axioms infinity_ramification
#print axioms infinity_pole_orders
end BealCM.FiveFibre
