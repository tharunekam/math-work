import FleetHelpers.IncompleteTournament

namespace FleetHelpers.BlockDeficit

open Finset
variable {I B : Type*} [Fintype I] [Fintype B]

/-- Complete square for an orientation whose missing pairs form independent
blocks. The outgoing square is summed at individual vertices, so cross
directions need not be constant on pairs of blocks. -/
theorem exact_gap (x o : I → ℝ) (s : B → ℝ)
    (massX : ∑ i,x i=1) (massB : ∑ j,s j=1)
    (pairs : 2*(∑ i,x i*o i)=1-(∑ j,s j^2)) :
    3*(∑ i,x i*(o i-1/3)^2)+(∑ j,s j*(1/3-s j)*(2/3-s j)) = 5/9-(1-(∑ j,s j^3)-3*(∑ i,x i*o i^2)) := by
  have point (i : I) : x i*(o i-1/3)^2=x i*o i^2-(2/3)*(x i*o i)+(1/9)*x i := by ring
  have block (j : B) : s j*(1/3-s j)*(2/3-s j)=s j^3-s j^2+(2/9)*s j := by ring
  have first := congrArg (fun f : I → ℝ => ∑ i,f i) (funext point)
  have second := congrArg (fun f : B → ℝ => ∑ i,f i) (funext block)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,massX,mul_one] at first
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,massB,mul_one] at second
  linarith only [first,second,pairs]

theorem gap (x o : I → ℝ) (s : B → ℝ) (D : ℝ)
    (massX : ∑ i,x i=1) (massB : ∑ j,s j=1)
    (pairs : 2*(∑ i,x i*o i)=1-(∑ j,s j^2))
    (score : D ≤ 1-(∑ j,s j^3)-3*(∑ i,x i*o i^2)) :
    3*(∑ i,x i*(o i-1/3)^2)+(∑ j,s j*(1/3-s j)*(2/3-s j)) ≤ 5/9-D := by
  rw [exact_gap x o s massX massB pairs]
  linarith only [score]

theorem cap (x o : I → ℝ) (s : B → ℝ) (D : ℝ)
    (xn : ∀ i,0≤x i) (sn : ∀ j,0≤s j) (massX : ∑ i,x i=1) (massB : ∑ j,s j=1)
    (small : ∀ j,s j≤1/3)
    (pairs : 2*(∑ i,x i*o i)=1-(∑ j,s j^2))
    (score : D ≤ 1-(∑ j,s j^3)-3*(∑ i,x i*o i^2)) : D≤5/9 := by
  have one := sum_nonneg (s := (univ : Finset I)) (fun i _ => mul_nonneg (xn i) (sq_nonneg (o i-1/3)))
  have two := sum_nonneg (s := (univ : Finset B)) (fun j _ =>
    mul_nonneg (mul_nonneg (sn j) (sub_nonneg.mpr (small j))) (by linarith only [small j] : 0≤2/3-s j))
  linarith only [one,two,gap x o s D massX massB pairs score]

/-- Equality forces each positive block and every positive vertex's
outgoing neighborhood to have mass one third. -/
theorem equality (x o : I → ℝ) (s : B → ℝ)
    (xn : ∀ i,0≤x i) (sn : ∀ j,0≤s j) (massX : ∑ i,x i=1) (massB : ∑ j,s j=1)
    (small : ∀ j,s j≤1/3) (pairs : 2*(∑ i,x i*o i)=1-(∑ j,s j^2))
    (score : (5/9:ℝ) ≤ 1-(∑ j,s j^3)-3*(∑ i,x i*o i^2)) :
    (∀ i,0<x i → o i=1/3) ∧ (∀ j,0<s j → s j=1/3) := by
  have en (i : I) : 0≤x i*(o i-1/3)^2 := mul_nonneg (xn i) (sq_nonneg _)
  have bn (j : B) : 0≤s j*(1/3-s j)*(2/3-s j) :=
    mul_nonneg (mul_nonneg (sn j) (sub_nonneg.mpr (small j))) (by linarith only [small j])
  have one := sum_nonneg (s := (univ : Finset I)) (fun i _ => en i)
  have two := sum_nonneg (s := (univ : Finset B)) (fun j _ => bn j)
  have slack := gap x o s (5/9) massX massB pairs score
  constructor
  · intro i hi
    have term := single_le_sum (f := fun i => x i*(o i-1/3)^2) (fun j _ => en j) (mem_univ i)
    have z : x i*(o i-1/3)^2=0 := le_antisymm (by linarith only [slack,two,term]) (en i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left hi.ne'))
  · intro j hj
    have term := single_le_sum (f := fun j => s j*(1/3-s j)*(2/3-s j)) (fun k _ => bn k) (mem_univ j)
    have z : s j*(1/3-s j)*(2/3-s j)=0 := le_antisymm (by linarith only [slack,one,term]) (bn j)
    have nz : 0<2/3-s j := by linarith only [small j]
    have zz := (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right nz.ne')).resolve_left hj.ne'
    linarith only [zz]

#print axioms exact_gap
#print axioms gap
#print axioms cap
#print axioms equality
end FleetHelpers.BlockDeficit
