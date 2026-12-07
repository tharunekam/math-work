import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos132.QuadraticCoefficientBounds

/-- Multiplying by the specified common denominator makes the rational integral. -/
def Integral (D : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (D:ℚ)*x=(z:ℚ)

theorem Integral.sum {D : ℕ} {x y : ℚ} (hx : Integral D x) (hy : Integral D y) :
    Integral D (x+y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b,by rw [mul_add,ha,hb,Int.cast_add]⟩

theorem Integral.sub {D : ℕ} {x y : ℚ} (hx : Integral D x) (hy : Integral D y) :
    Integral D (x-y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a-b,by rw [mul_sub,ha,hb,Int.cast_sub]⟩

theorem Integral.prod {D E : ℕ} {x y : ℚ} (hx : Integral D x) (hy : Integral E y) :
    Integral (D*E) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,?_⟩
  rw [Nat.cast_mul,Int.cast_mul,←ha,←hb]
  ring

theorem Integral.enlarge {D L : ℕ} {x : ℚ} (hx : Integral D x) (h : D∣L) : Integral L x := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨a,ha⟩ := hx
  refine ⟨(k:ℤ)*a,?_⟩
  push_cast
  rw [←ha]
  ring

structure Pair where
  a : ℚ
  b : ℚ

structure Rule where
  linear : ℚ
  constant : ℚ

def Pair.common (p : Pair) (D : ℕ) : Prop := Integral D p.a ∧ Integral D p.b
def Pair.bounded (p : Pair) (H : ℚ) : Prop := |p.a|≤H ∧ |p.b|≤H

def Pair.add (p q : Pair) : Pair := ⟨p.a+q.a,p.b+q.b⟩
def Pair.sub (p q : Pair) : Pair := ⟨p.a-q.a,p.b-q.b⟩

def Rule.mul (F : Rule) (p q : Pair) : Pair :=
  ⟨p.a*q.a+F.constant*(p.b*q.b),p.a*q.b+p.b*q.a+F.linear*(p.b*q.b)⟩

def Pair.eval (t : ℝ) (p : Pair) : ℝ := (p.a:ℝ)+(p.b:ℝ)*t

theorem Rule.eval_mul (F : Rule) {t : ℝ}
    (relation : t^2=(F.linear:ℝ)*t+(F.constant:ℝ)) (p q : Pair) :
    (F.mul p q).eval t=p.eval t*q.eval t := by
  simp only [Pair.eval,Rule.mul,Rat.cast_add,Rat.cast_mul]
  linear_combination -(p.b:ℝ)*(q.b:ℝ)*relation

theorem Rule.common_mul (F : Rule) {S D E : ℕ} {p q : Pair}
    (constant : Integral S F.constant) (linear : Integral S F.linear)
    (hp : p.common D) (hq : q.common E) : (F.mul p q).common (S*(D*E)) := by
  have enlarge : D*E ∣ S*(D*E) := ⟨S,Nat.mul_comm _ _⟩
  have ac := (hp.1.prod hq.1).enlarge enlarge
  have ad := (hp.1.prod hq.2).enlarge enlarge
  have bc := (hp.2.prod hq.1).enlarge enlarge
  have bd := hp.2.prod hq.2
  exact ⟨ac.sum (constant.prod bd),(ad.sum bc).sum (linear.prod bd)⟩

theorem Rule.bounded_mul (F : Rule) {X Y K : ℚ} (hx : 0≤X) (hy : 0≤Y)
    (c : 2+|F.constant|≤K) (b : 2+|F.linear|≤K) {p q : Pair}
    (hp : p.bounded X) (hq : q.bounded Y) : (F.mul p q).bounded (K*X*Y) := by
  have pairBound {x y : ℚ} (u : |x|≤X) (v : |y|≤Y) : |x*y|≤X*Y := by
    rw [abs_mul]
    exact mul_le_mul u v (abs_nonneg y) hx
  have ac := pairBound hp.1 hq.1
  have ad := pairBound hp.1 hq.2
  have bc := pairBound hp.2 hq.1
  have bd := pairBound hp.2 hq.2
  have C : |F.constant*(p.b*q.b)|≤|F.constant|*(X*Y) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bd (abs_nonneg _)
  have B : |F.linear*(p.b*q.b)|≤|F.linear|*(X*Y) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bd (abs_nonneg _)
  constructor
  · change |p.a*q.a+F.constant*(p.b*q.b)|≤_
    calc
      _ ≤ |p.a*q.a| + |F.constant*(p.b*q.b)| := abs_add_le _ _
      _ ≤ X*Y + |F.constant|*(X*Y) := add_le_add ac C
      _ = (1+|F.constant|)*(X*Y) := by ring
      _ ≤ K*(X*Y) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hx hy)
      _ = _ := by ring
  · change |p.a*q.b+p.b*q.a+F.linear*(p.b*q.b)|≤_
    calc
      _ ≤ |p.a*q.b+p.b*q.a| + |F.linear*(p.b*q.b)| := abs_add_le _ _
      _ ≤ (|p.a*q.b|+|p.b*q.a|) + |F.linear*(p.b*q.b)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (X*Y+X*Y)+|F.linear|*(X*Y) := add_le_add (add_le_add ad bc) B
      _ = (2+|F.linear|)*(X*Y) := by ring
      _ ≤ K*(X*Y) := mul_le_mul_of_nonneg_right b (mul_nonneg hx hy)
      _ = _ := by ring

end Erdos132.QuadraticCoefficientBounds
#print axioms Erdos132.QuadraticCoefficientBounds.Rule.eval_mul
#print axioms Erdos132.QuadraticCoefficientBounds.Rule.common_mul
#print axioms Erdos132.QuadraticCoefficientBounds.Rule.bounded_mul
