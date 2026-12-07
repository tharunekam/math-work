import Mathlib

namespace Fleet661

theorem rationalHeight_conic_identity (u v : ℝ) :
    (u * v)^2 + ((3*v^2 + u^2)/2)^2 =
      (2*u*v)^2 + ((3*v^2 - u^2)/2)^2 := by
  ring

theorem rationalHeight_collision_product (x X y Y : ℝ)
    (h : x^2+y^2 = X^2+Y^2) :
    (y-Y)*(y+Y) = X^2-x^2 := by
  nlinarith

theorem rationalHeight_fixed_difference (x X y Y z Z : ℝ)
    (hx : x^2 ≠ X^2)
    (h1 : x^2+y^2 = X^2+Y^2)
    (h2 : x^2+z^2 = X^2+Z^2)
    (hd : y-Y = z-Z) : y=z ∧ Y=Z := by
  have hp1 := rationalHeight_collision_product x X y Y h1
  have hp2 := rationalHeight_collision_product x X z Z h2
  have hn : y-Y ≠ 0 := by
    intro h
    have he : y = Y := sub_eq_zero.mp h
    apply hx
    rw [he] at h1
    linarith
  have hz : (y-Y)*((y+Y)-(z+Z)) = 0 := by
    rw [mul_sub, hp1, hd, hp2, sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact (hn h).elim
  · constructor <;> linarith

theorem rationalHeight_fixed_sum (x X y Y z Z : ℝ)
    (hx : x^2 ≠ X^2)
    (h1 : x^2+y^2 = X^2+Y^2)
    (h2 : x^2+z^2 = X^2+Z^2)
    (hd : y+Y = z+Z) : y=z ∧ Y=Z := by
  have h1' : x^2+y^2 = X^2+(-Y)^2 := by simpa using h1
  have h2' : x^2+z^2 = X^2+(-Z)^2 := by simpa using h2
  have hd' : y-(-Y) = z-(-Z) := by simpa using hd
  obtain ⟨h, h'⟩ := rationalHeight_fixed_difference x X y (-Y) z (-Z) hx h1' h2' hd'
  exact ⟨h, by linarith⟩

theorem rationalHeight_denominator_product (q a b k l x X : ℤ)
    (h : (q*x)^2+(q*k+a)^2 = (q*X)^2+(q*l+b)^2) :
    q^2 ∣ ((q*k+a)-(q*l+b))*((q*k+a)+(q*l+b)) := by
  refine ⟨X^2-x^2, ?_⟩
  calc
    ((q*k+a)-(q*l+b))*((q*k+a)+(q*l+b)) =
        (q*k+a)^2-(q*l+b)^2 := by ring
    _ = (q*X)^2-(q*x)^2 := by linarith
    _ = q^2*(X^2-x^2) := by ring

theorem rationalHeight_distinct_rows (v k l : ℝ)
    (h : (k+v)^2 = (l+v)^2) :
    k=l ∨ 2*v = -(k+l) := by
  have hz : (k-l)*(k+l+2*v)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h' | h'
  · left; linarith
  · right; linarith

end Fleet661
