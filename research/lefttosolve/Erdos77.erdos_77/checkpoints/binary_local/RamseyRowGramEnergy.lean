import RamseyRowGramGraph

namespace Erdos77RowBalls

open Erdos77Conference

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem four_square (x y z w : ℤ) :
    (x+y+z+w)^2≤4*(x^2+y^2+z^2+w^2) := by
  nlinarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (x-w),
    sq_nonneg (y-z),sq_nonneg (y-w),sq_nonneg (z-w)]

/-- Summed graph correlations from local imbalances and the same-color
deficits. The separate diagonal accounts for its exact N² per vertex. -/
theorem openGram_energy_raw (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : ℕ} (s C : ℤ) (gap : s=4*(B:ℤ)+1-Fintype.card V)
    (cr : (s-3)^2≤C) (cb : (s+1)^2≤C) (nonneg : ∀u v,0≤edgeDeficit G B u v) :
    let N:=(Fintype.card V:ℤ)
    let E:=∑u : V,(∑x : V,edgeSign G u x)^2
    let Z:=∑u : V,∑v : V,edgeDeficit G B u v
    (∑u : V,∑v : V,(openGram G u v)^2)≤N^3+4*(N^2*C+2*N*E+16*B*Z) := by
  let N:=(Fintype.card V:ℤ)
  let a:=fun u : V=>∑x : V,edgeSign G u x
  let z:=edgeDeficit G B
  let d:=fun u v : V=>if v=u then N^2 else 0
  have cp : 0≤C:=(sq_nonneg _).trans cr
  have bound (u v : V) : z u v≤B := by
    dsimp only [z,edgeDeficit,edgeBudget]
    split <;> omega
  have sqz (u v : V) : (z u v)^2≤(B:ℤ)*z u v := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (bound u v) (nonneg u v)
  have each (u v : V) : (openGram G u v)^2≤
      d u v+4*(C+(a u)^2+(a v)^2+16*B*z u v) := by
    have bz : 0≤(B:ℤ)*z u v:=mul_nonneg (Int.natCast_nonneg _) (nonneg u v)
    by_cases ne : u=v
    · subst v
      rw [openGram_diagonal]
      change N^2≤(if u=u then N^2 else 0)+4*(C+(a u)^2+(a u)^2+16*B*z u u)
      rw [if_pos rfl]
      nlinarith only [cp,sq_nonneg (a u),bz]
    have eqn:=openGram_deficit_formula G B ne
    change openGram G u v=(if G.Adj u v then _ else _)-4*z u v at eqn
    rw [←gap] at eqn
    change (openGram G u v)^2≤(if v=u then N^2 else 0)+4*(C+(a u)^2+(a v)^2+16*B*z u v)
    rw [if_neg ne.symm,zero_add,eqn]
    by_cases red : G.Adj u v
    · rw [if_pos red]
      change ((s-3)-(a u+a v)-4*z u v)^2≤4*(C+(a u)^2+(a v)^2+16*B*z u v)
      nlinarith only [four_square (s-3) (-(a u)) (-(a v)) (-4*z u v),cr,sqz u v]
    · rw [if_neg red]
      change ((s+1)+(a u+a v)-4*z u v)^2≤4*(C+(a u)^2+(a v)^2+16*B*z u v)
      nlinarith only [four_square (s+1) (a u) (a v) (-4*z u v),cb,sqz u v]
  have sd : (∑u : V,∑v : V,d u v)=N^3 := by
    have dr (u : V) : (∑v : V,d u v)=N^2:=by simp [d]
    simp_rw [dr]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change N*N^2=N^3
    ring
  have total:=Finset.sum_le_sum (s:=Finset.univ)
    (fun u _ =>Finset.sum_le_sum (s:=Finset.univ) (fun v _=>each u v))
  refine total.trans_eq ?_
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,sd]
  change _=N^3+4*(N^2*C+2*N*(∑u : V,(a u)^2)+16*B*(∑u : V,∑v : V,z u v))
  dsimp only [N]
  ring

/-- The total signed Gram entries of all ordered pairs are bounded
by the sum of squared centered degrees, even at a nonregular order. -/
theorem openGram_first_raw (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑u : V,∑v : V,openGram G u v)≤
      2*(∑u : V,(∑x : V,edgeSign G u x)^2)+2*(Fintype.card V:ℤ) := by
  rw [openGram_sum]
  have bound (a : ℤ) : (a-1)^2≤2*a^2+2:=by nlinarith only [sq_nonneg (a+1)]
  have h:=Finset.sum_le_sum (s:=Finset.univ)
    (fun u _=>bound (∑x : V,edgeSign G u x))
  simpa only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_comm (Fintype.card V:ℤ) 2] using h

end Erdos77RowBalls

#print axioms Erdos77RowBalls.openGram_energy_raw
#print axioms Erdos77RowBalls.openGram_first_raw
