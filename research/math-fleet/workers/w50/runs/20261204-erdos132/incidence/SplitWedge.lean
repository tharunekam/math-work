import Mathlib
open scoped BigOperators

namespace Erdos132.SplitWedge

theorem orthogonal_pair_antipodal (a b x y z w : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (h₁ : a*x+b*y=0) (h₂ : a*z+b*w=0)
    (hn : x^2+y^2=z^2+w^2)
    (hne : x ≠ z ∨ y ≠ w) : x+z=0 ∧ y+w=0 := by
  have hax : a*((x-z)*(y+w)-(y-w)*(x+z))=0 := by
    linear_combination (y+w)*(h₁-h₂)-(y-w)*(h₁+h₂)
  have hbx : b*((x-z)*(y+w)-(y-w)*(x+z))=0 := by
    linear_combination (x-z)*(h₁+h₂)-(x+z)*(h₁-h₂)
  have hdet : (x-z)*(y+w)-(y-w)*(x+z)=0 := by
    rcases hab with ha | hb
    · exact (mul_eq_zero.mp hax).resolve_left ha
    · exact (mul_eq_zero.mp hbx).resolve_left hb
  have hdot : (x-z)*(x+z)+(y-w)*(y+w)=0 := by
    linear_combination hn
  have hprod : ((x-z)^2+(y-w)^2)*((x+z)^2+(y+w)^2)=0 := by
    calc
      _ = ((x-z)*(x+z)+(y-w)*(y+w))^2+
        ((x-z)*(y+w)-(y-w)*(x+z))^2 := by ring
      _ = 0 := by rw [hdot,hdet]; norm_num
  have hpos : 0 < (x-z)^2+(y-w)^2 := by
    rcases hne with hx | hy
    · have hp : 0 < (x-z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
      nlinarith [sq_nonneg (y-w)]
    · have hp : 0 < (y-w)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
      nlinarith [sq_nonneg (x-z)]
  have hs := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos)
  have hxs : (x+z)^2=0 := by nlinarith [sq_nonneg (x+z),sq_nonneg (y+w)]
  have hys : (y+w)^2=0 := by nlinarith [sq_nonneg (x+z),sq_nonneg (y+w)]
  have hxm : (x+z)*(x+z)=0 := by simpa [pow_two] using hxs
  have hym : (y+w)*(y+w)=0 := by simpa [pow_two] using hys
  exact ⟨(mul_eq_zero.mp hxm).elim id id, (mul_eq_zero.mp hym).elim id id⟩

/-- Endpoints are translated to (a,b) and (-a,-b).
Two distinct common D-neighbors are opposite about their midpoint. -/
theorem complement_chord (D a b x y z w : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : x ≠ z ∨ y ≠ w)
    (h₁ : (x-a)^2+(y-b)^2=D)
    (h₂ : (x+a)^2+(y+b)^2=D)
    (h₃ : (z-a)^2+(w-b)^2=D)
    (h₄ : (z+a)^2+(w+b)^2=D) :
    ((2*a)^2+(2*b)^2)+((x-z)^2+(y-w)^2)=4*D := by
  have hx : a*x+b*y=0 := by linear_combination (h₂-h₁)/4
  have hz : a*z+b*w=0 := by linear_combination (h₄-h₃)/4
  have hn : x^2+y^2=z^2+w^2 := by
    linear_combination (h₁+h₂-h₃-h₄)/2
  obtain ⟨hxx,hyy⟩ := orthogonal_pair_antipodal a b x y z w hab hx hz hn hne
  have hzx : z = -x := by linarith
  have hwy : w = -y := by linarith
  rw [hzx,hwy]
  linear_combination 2*h₁+2*h₂

theorem wedge_pointwise (d c : ℤ) (hd : 0 ≤ d)
    (hc : 2*c=d*(d-1)) : d-1 ≤ c := by
  by_cases h : d ≤ 1
  · have h' : d=0 ∨ d=1 := by omega
    rcases h' with h' | h' <;> subst d <;> norm_num at * <;> omega
  · have h' : 2 ≤ d := by omega
    nlinarith [mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ d-2 by omega)]

/-- Aggregate the integer wedge inequality without an average-degree loss.
The geometric wedge count and its palette capacity are separate inputs. -/
theorem aggregate_wedge_bound {ι : Type*} (s : Finset ι)
    (d w : ι → ℤ) (m B : ℤ)
    (hd : ∀ i ∈ s, 0 ≤ d i)
    (hw : ∀ i ∈ s, 2*w i=d i*(d i-1))
    (hdegree : (∑ i ∈ s, d i)=2*m)
    (hbudget : (∑ i ∈ s, w i) ≤ B) :
    2*m ≤ (s.card : ℤ)+B := by
  have hs : (∑ i ∈ s, d i) ≤ ∑ i ∈ s, (w i+1) :=
    Finset.sum_le_sum (fun i hi => by
      have hh := wedge_pointwise (d i) (w i) (hd i hi) (hw i hi)
      omega)
  rw [Finset.sum_add_distrib, hdegree] at hs
  have hcard : (∑ _i ∈ s, (1:ℤ)) = (s.card : ℤ) := by simp
  rw [hcard] at hs
  linarith

theorem rarity_of_wedge_budget {ι : Type*} (s : Finset ι)
    (d w : ι → ℤ) (m B : ℤ)
    (hd : ∀ i ∈ s, 0 ≤ d i)
    (hw : ∀ i ∈ s, 2*w i=d i*(d i-1))
    (hdegree : (∑ i ∈ s, d i)=2*m)
    (hbudget : (∑ i ∈ s, w i) ≤ B)
    (hsmall : B ≤ (s.card : ℤ)) :
    m ≤ (s.card : ℤ) := by
  have hh := aggregate_wedge_bound s d w m B hd hw hdegree hbudget
  linarith

/-- Every integer tangent of the convex binomial wedge count. -/
theorem wedge_integer_tangent (d w t : ℤ)
    (hw : 2*w=d*(d-1)) :
    2*t*d-t*(t+1) ≤ 2*w := by
  have hp : 0 ≤ (d-t)*(d-t-1) := by
    by_cases h : d ≤ t
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith

theorem aggregate_tangent_bound {ι : Type*} (s : Finset ι)
    (d w : ι → ℤ) (m B t : ℤ)
    (hw : ∀ i ∈ s, 2*w i=d i*(d i-1))
    (hdegree : (∑ i ∈ s, d i)=2*m)
    (hbudget : (∑ i ∈ s, w i) ≤ B) :
    4*t*m ≤ 2*B+(s.card : ℤ)*t*(t+1) := by
  have hs : (∑ i ∈ s, (2*t*d i-t*(t+1))) ≤ ∑ i ∈ s, 2*w i :=
    Finset.sum_le_sum (fun i hi => wedge_integer_tangent (d i) (w i) t (hw i hi))
  have hL : (∑ i ∈ s, (2*t*d i-t*(t+1))) =
      4*t*m-(s.card : ℤ)*t*(t+1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdegree]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hR : (∑ i ∈ s, 2*w i) = 2*(∑ i ∈ s, w i) := by
    rw [Finset.mul_sum]
  rw [hL,hR] at hs
  linarith

theorem rare_of_budget_card_add_three {ι : Type*} (s : Finset ι)
    (d w : ι → ℤ) (m B : ℤ)
    (hw : ∀ i ∈ s, 2*w i=d i*(d i-1))
    (hdegree : (∑ i ∈ s, d i)=2*m)
    (hbudget : (∑ i ∈ s, w i) ≤ B)
    (hsmall : B ≤ (s.card : ℤ)+3) :
    m ≤ (s.card : ℤ) := by
  have hh := aggregate_tangent_bound s d w m B 2 hw hdegree hbudget
  norm_num at hh
  omega

end Erdos132.SplitWedge
#print axioms Erdos132.SplitWedge.orthogonal_pair_antipodal
#print axioms Erdos132.SplitWedge.complement_chord
#print axioms Erdos132.SplitWedge.wedge_pointwise
#print axioms Erdos132.SplitWedge.aggregate_wedge_bound
#print axioms Erdos132.SplitWedge.rarity_of_wedge_budget
#print axioms Erdos132.SplitWedge.wedge_integer_tangent
#print axioms Erdos132.SplitWedge.aggregate_tangent_bound
#print axioms Erdos132.SplitWedge.rare_of_budget_card_add_three
