import Mathlib

namespace Fleet661.MixedBisectors

/-- Isotropic perpendicular identity in a residue ring, using an explicit inverse. -/
theorem norm_zero_of_primitive_isotropic_dot {R : Type*} [CommRing R]
    (x y u v z : R) (hx : x*z=1)
    (hn : x^2+y^2=0) (hd : x*u+y*v=0) :
    u^2+v^2=0 := by
  have he : x^2*(u^2+v^2)=0 := by
    linear_combination (x*u-y*v)*hd+v^2*hn
  calc
    u^2+v^2 = (x*z)^2*(u^2+v^2) := by rw [hx]; ring
    _ = z^2*(x^2*(u^2+v^2)) := by ring
    _ = 0 := by rw [he]; ring

theorem secant_norm_divisor (g u v J I : ℤ)
    (hg : J ∣ g) (hn : I ∣ u^2+v^2) :
    J^2*I ∣ (g*u)^2+(g*v)^2 := by
  obtain ⟨a,ha⟩ := hg
  obtain ⟨b,hb⟩ := hn
  refine ⟨a^2*b, ?_⟩
  rw [ha]
  calc
    (J*a*u)^2+(J*a*v)^2 = J^2*a^2*(u^2+v^2) := by ring
    _ = J^2*I*(a^2*b) := by rw [hb]; ring

theorem mixed_weighted_budget (E W N B T U V r : ℝ)
    (hlo : (E/2-N/4)*T ≤ W)
    (hhi : W ≤ E*(r-U-V/2-T/2)+B*(T+U/2)) :
    E*(U+V/2+T-r) ≤ N*T/4+B*(T+U/2) := by
  nlinarith only [hlo,hhi]

theorem mixed_palette_from_energy (n K E gap t u : ℝ)
    (hn : 0<n) (hK : 0<K) (hgap : 0<gap)
    (hE : n^3 ≤ K*(n^2+2*E))
    (hT : E*gap ≤ n^2*t/4+n*(n-1)/2*(t+u/2)) :
    n^2*gap ≤ K*(n*gap+(3*n/2-1)*t+(n-1)*u/2) := by
  have hh := mul_le_mul_of_nonneg_right hE (le_of_lt hgap)
  have hhh := mul_le_mul_of_nonneg_left hT (le_of_lt hK)
  by_contra! h
  have hpos := mul_pos hn (sub_pos.mpr h)
  nlinarith only [hh,hhh,hpos]

/-- Abstract parity-word recurrence with a nonflipping and b flipping choices. -/
def parityCount (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | k+1 =>
    (a*(parityCount a b k).1+b*(parityCount a b k).2,
     b*(parityCount a b k).1+a*(parityCount a b k).2)

theorem parityCount_sum (a b : ℤ) (k : ℕ) :
    (parityCount a b k).1+(parityCount a b k).2=(a+b)^k := by
  induction k with
  | zero => simp [parityCount]
  | succ k ih =>
    change (a*(parityCount a b k).1+b*(parityCount a b k).2)+
      (b*(parityCount a b k).1+a*(parityCount a b k).2)=(a+b)^(k+1)
    rw [pow_succ]
    linear_combination (a+b)*ih

theorem parityCount_diff (a b : ℤ) (k : ℕ) :
    (parityCount a b k).1-(parityCount a b k).2=(a-b)^k := by
  induction k with
  | zero => simp [parityCount]
  | succ k ih =>
    change (a*(parityCount a b k).1+b*(parityCount a b k).2)-
      (b*(parityCount a b k).1+a*(parityCount a b k).2)=(a-b)^(k+1)
    rw [pow_succ]
    linear_combination (a-b)*ih

theorem parityCount_even_twice (a b : ℤ) (k : ℕ) :
    2*(parityCount a b k).1=(a+b)^k+(a-b)^k := by
  linear_combination parityCount_sum a b k+parityCount_diff a b k

theorem parityCount_odd_twice (a b : ℤ) (k : ℕ) :
    2*(parityCount a b k).2=(a+b)^k-(a-b)^k := by
  linear_combination parityCount_sum a b k-parityCount_diff a b k

theorem ternary_even_twice (k : ℕ) :
    2*(parityCount 1 2 k).1=(3:ℤ)^k+(-1:ℤ)^k := by
  simpa using parityCount_even_twice 1 2 k

theorem signed_triangle_vector_count_twice (k : ℕ) :
    2*(parityCount 3 4 k).2=(7:ℤ)^k-(-1:ℤ)^k := by
  simpa using parityCount_odd_twice 3 4 k

end Fleet661.MixedBisectors
