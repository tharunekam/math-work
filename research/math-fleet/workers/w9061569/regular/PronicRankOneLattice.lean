import Mathlib

namespace Erdos552
open scoped BigOperators

/-- The diagonal terms of a nonnegative mixed closed-leave cube can be retained. -/
theorem pronic_rank_one_mixed_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Q : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hQ : ∀ i j, 0 ≤ Q i j) :
    (∑ i, (A*Q) i i * (Q*Q) i i) ≤ Matrix.trace ((A*Q)*(Q*Q)) := by
  classical
  have hAQ (i j : ι) : 0 ≤ (A*Q) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hQ k j))
  have hQQ (i j : ι) : 0 ≤ (Q*Q) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hQ i k) (hQ k j))
  change (∑ i, (A*Q) i i * (Q*Q) i i) ≤ ∑ i, ((A*Q)*(Q*Q)) i i
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (fun j _ => mul_nonneg (hAQ i j) (hQQ j i))
    (Finset.mem_univ i)

/-- The retained diagonal lower bound already eliminates balanced shifts at least four. -/
theorem pronic_rank_one_diagonal_cap (a : ℝ) (ha : 4 ≤ a) :
    39/8-a-1/(4*(a-1)) < 3/2*(1-1/(4*(a-1))) := by
  have hd : 0 < 4*(a-1) := by linarith
  have hi : 1/(4*(a-1)) ≤ (1:ℝ)/12 := by
    apply (div_le_iff₀ hd).2
    linarith
  linarith

/-- The balanced four-root polynomial is asymptotically constant on its bulk. -/
def pronicRankOnePoly (d a x : ℝ) : ℝ :=
  (d-x^2)^2 + 2*(a-1)*x*(d-x^2) - (2*a-1)*d

theorem pronic_rank_one_cluster (h a : ℝ) :
    pronicRankOnePoly (h*(h+1)) a h = -(2*a-1)*h ∧
    pronicRankOnePoly (h*(h+1)) a (-h-1) = (2*a-1)*(h+1) ∧
    pronicRankOnePoly (h*(h+1)) a (h+a) =
      -a^4+2*a^3+h*(-2*a^3+6*a^2-4*a+1) ∧
    pronicRankOnePoly (h*(h+1)) a (-h+a-1) =
      -a^4+4*a^3-6*a^2+4*a-1+h*(2*a^3-6*a^2+4*a-1) := by
  unfold pronicRankOnePoly
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- The off-diagonal center is a quarter away from the nearest integer. -/
theorem pronic_rank_one_quarter_gap (a n : ℤ) :
    (1:ℝ)/16 ≤ ((n:ℝ)-(3*(a:ℝ)-3/4))^2 := by
  have hh : 1 ≤ 4*n-12*a+3 ∨ 4*n-12*a+3 ≤ -1 := by omega
  rcases hh with hp | hn
  · have hp' : (1:ℝ) ≤ 4*(n:ℝ)-12*(a:ℝ)+3 := by exact_mod_cast hp
    nlinarith only [hp', sq_nonneg ((n:ℝ)-(3*(a:ℝ)-3/4)-1/4)]
  · have hn' : 4*(n:ℝ)-12*(a:ℝ)+3 ≤ (-1:ℝ) := by exact_mod_cast hn
    nlinarith only [hn', sq_nonneg ((n:ℝ)-(3*(a:ℝ)-3/4)+1/4)]

/-- Opposite signed products in the quarter-residue lattice have magnitude at least 9/4. -/
theorem pronic_rank_one_opposite_product (u v w : ℤ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hum : u%4=3) (hvm : v%4=3) (hwm : w%4=1)
    (hprod : u*v=w^2) : 9 ≤ w := by
  have hu3 : 3 ≤ u := by omega
  have hv3 : 3 ≤ v := by omega
  by_contra! h
  have hc : w=1 ∨ w=5 := by omega
  rcases hc with rfl | rfl
  · have hm := mul_le_mul hu3 hv3 (by norm_num : (0:ℤ)≤3) (by omega : 0≤u)
    nlinarith only [hm,hprod]
  · have hu8 : u ≤ 8 := by
      by_contra! hh
      have hm := mul_le_mul (show 9≤u by omega) hv3
        (by norm_num : (0:ℤ)≤3) (by omega : 0≤u)
      nlinarith only [hm,hprod]
    have hv8 : v ≤ 8 := by
      by_contra! hh
      have hm := mul_le_mul hu3 (show 9≤v by omega)
        (by norm_num : (0:ℤ)≤9) (by omega : 0≤u)
      nlinarith only [hm,hprod]
    have hu' : u=3 ∨ u=7 := by omega
    have hv' : v=3 ∨ v=7 := by omega
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> norm_num at hprod

/-- Equality in the opposite-product lower bound has unequal endpoint magnitudes. -/
theorem pronic_rank_one_opposite_equality (u v : ℤ)
    (hu : 0 < u) (hv : 0 < v) (hum : u%4=3) (hvm : v%4=3)
    (hprod : u*v=81) :
    (u=3 ∧ v=27) ∨ (u=27 ∧ v=3) := by
  have hu3 : 3≤u := by omega
  have hv3 : 3≤v := by omega
  have hu27 : u≤27 := by
    by_contra! hh
    have hm := mul_le_mul (show 28≤u by omega) hv3
      (by norm_num : (0:ℤ)≤3) (by omega : 0≤u)
    nlinarith only [hm,hprod]
  have hc : u=3 ∨ u=7 ∨ u=11 ∨ u=15 ∨ u=19 ∨ u=23 ∨ u=27 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The pointwise supporting chord for a mean-zero two-sided support. -/
theorem pronic_rank_one_chord (a b x : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : x ≤ -b ∨ a ≤ x) :
    a*b+(a-b)*x ≤ x^2 := by
  rcases hx with hx | hx
  · have h := mul_nonneg_of_nonpos_of_nonpos
      (show x-a≤0 by linarith) (show x+b≤0 by linarith)
    nlinarith only [h]
  · have h := mul_nonneg (show 0≤x-a by linarith) (show 0≤x+b by linarith)
    nlinarith only [h]

/-- The signless Laplacian identity, valid without regularity. -/
theorem pronic_rank_one_signless {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℝ) (x : ι → ℝ) (hs : ∀ i j, Q i j = Q j i) :
    (∑ i, ∑ j, Q i j*(x i+x j)^2) =
      2*(∑ i, ∑ j, Q i j*(x i)^2) + 2*(∑ i, ∑ j, Q i j*x i*x j) := by
  have hswap : (∑ i, ∑ j, Q i j*(x j)^2) = ∑ i, ∑ j, Q i j*(x i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  calc
    _ = ∑ i, ∑ j, (Q i j*(x i)^2 + Q i j*(x j)^2 + 2*(Q i j*x i*x j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hswap]
      ring

/-- Distinct positive magnitudes cannot give a zero sum at either same-sign or opposite-sign edge. -/
theorem pronic_rank_one_two_value_nonzero (a b x y : ℝ)
    (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (hx : x=a ∨ x= -b) (hy : y=a ∨ y= -b) : x+y≠0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> intro h
  · linarith
  · apply hab
    linarith
  · apply hab
    linarith
  · linarith

end Erdos552

#print axioms Erdos552.pronic_rank_one_mixed_diagonal
#print axioms Erdos552.pronic_rank_one_diagonal_cap
#print axioms Erdos552.pronic_rank_one_cluster
#print axioms Erdos552.pronic_rank_one_quarter_gap
#print axioms Erdos552.pronic_rank_one_opposite_product
#print axioms Erdos552.pronic_rank_one_opposite_equality
#print axioms Erdos552.pronic_rank_one_chord
#print axioms Erdos552.pronic_rank_one_signless
#print axioms Erdos552.pronic_rank_one_two_value_nonzero
