import SevenGridField

set_option exponentiation.threshold 1024

open scoped goldenRatio
namespace A154258.SevenGrid

private theorem single_bounds : ∀ i : Fin 300,
    -(2:ℤ)^190 ≤ (coeff i.val).1 ∧ (coeff i.val).1 ≤ (2:ℤ)^190 ∧
    -(2:ℤ)^190 ≤ (coeff i.val).2 ∧ (coeff i.val).2 ≤ (2:ℤ)^190 ∧
    0 ≤ denom*(2*(coeff i.val).2-(coeff i.val).1)+phiNumerator*(2*(coeff i.val).1+(coeff i.val).2) ∧
    0 ≤ denom*(coeff i.val).1+phiNumerator*(coeff i.val).2 := by decide +kernel

private theorem exact_bracket (i j : Fin 300) :
    denom*(grid i.val j.val : ℤ) ≤ scaledNum i.val j.val ∧
    scaledNum i.val j.val < denom*(grid i.val j.val : ℤ)+denom ∧
    -(denom:ℤ) < 10000*basisV i.val j.val ∧ 10000*basisV i.val j.val < denom := by
  obtain ⟨ia,ib,ic,id,ie,_⟩ := single_bounds i
  obtain ⟨_,_,ja,jb,_,je⟩ := single_bounds j
  have dp : 0<denom := by norm_num [denom]
  have nonneg : 0≤scaledNum i.val j.val := by
    unfold scaledNum basisU basisV
    nlinarith only [ie,je]
  have geq : grid i.val j.val = (scaledNum i.val j.val / denom).toNat := by
    cases h : coeff i.val with
    | mk a b =>
      cases k : coeff j.val with
      | mk c d => simp [grid,scaledNum,basisU,basisV,h,k]
  have geqi : (grid i.val j.val : ℤ) = scaledNum i.val j.val / denom := by
    rw [geq,Int.toNat_of_nonneg (Int.ediv_nonneg nonneg dp.le)]
  have hr := Int.emod_add_mul_ediv (scaledNum i.val j.val) denom
  have hr0 := Int.emod_nonneg (scaledNum i.val j.val) dp.ne'
  have hr1 := Int.emod_lt_of_pos (scaledNum i.val j.val) dp
  rw [← geqi] at hr
  refine ⟨by omega,by omega,?_,?_⟩ <;>
    unfold basisV denom <;> norm_num at ia ib ic id ja jb ⊢ <;> omega

/-- Denominator times the exact golden ratio differs from its rational numerator by under one. -/
theorem phi_within_unit : 0 ≤ (denom : ℝ)*φ - (phiNumerator : ℝ) ∧
    (denom : ℝ)*φ - (phiNumerator : ℝ) < 1 := by
  let m : ℝ := 2^308
  let z : ℝ := (phiNumerator : ℝ)-m
  have mp : 0 < m := by norm_num [m]
  have zp : 0 ≤ z := by norm_num [z,m,phiNumerator]
  have actual : 0 ≤ Real.sqrt 5*m := mul_nonneg (Real.sqrt_nonneg _) mp.le
  have eql : (Real.sqrt 5*m)^2=5*m^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  have zlo : z^2 ≤ 5*m^2 := by norm_num [z,m,phiNumerator]
  have zhi : 5*m^2 < (z+1)^2 := by norm_num [z,m,phiNumerator]
  have lower : z ≤ Real.sqrt 5*m := by
    by_contra! h
    have sq := mul_pos (sub_pos.mpr h) (by linarith only [h,actual] : 0 < z+Real.sqrt 5*m)
    nlinarith only [sq,eql,zlo]
  have upper : Real.sqrt 5*m < z+1 := by
    by_contra! h
    have sq := mul_nonneg (sub_nonneg.mpr h) (by linarith only [actual,zp] : 0 ≤ Real.sqrt 5*m+(z+1))
    nlinarith only [sq,eql,zhi]
  have two : (denom : ℝ) = 2*m := by norm_num [denom,m]
  rw [two]
  change 0 ≤ 2*m*((1+Real.sqrt 5)/2)-(phiNumerator:ℝ) ∧
    2*m*((1+Real.sqrt 5)/2)-(phiNumerator:ℝ) < 1
  dsimp only [z] at lower upper
  constructor <;> nlinarith only [lower,upper]

/-- Quantitative rounding statement for any two codes, including omitted coordinates. -/
theorem grid_error (i j : Fin 300) :
    |10000*(Real.sqrt 5*value i.val + value j.val)-(grid i.val j.val : ℝ)| < 2 := by
  obtain ⟨fl,fu,vl,vu⟩ := exact_bracket i j
  have dp : (0:ℝ)<(denom:ℝ) := by norm_num [denom]
  have fL : (denom:ℝ)*(grid i.val j.val:ℝ) ≤ (scaledNum i.val j.val : ℝ) := by exact_mod_cast fl
  have fU : (scaledNum i.val j.val:ℝ) < (denom:ℝ)*(grid i.val j.val:ℝ)+(denom:ℝ) := by exact_mod_cast fu
  have vL : -(denom:ℝ) < 10000*(basisV i.val j.val:ℝ) := by exact_mod_cast vl
  have vU : 10000*(basisV i.val j.val:ℝ) < (denom:ℝ) := by exact_mod_cast vu
  let e : ℝ := (denom:ℝ)*φ-(phiNumerator:ℝ)
  have ee : 0≤e ∧ e<1 := phi_within_unit
  have pm : |10000*(basisV i.val j.val:ℝ)*e| < (denom:ℝ) := by
    rw [abs_mul,abs_of_nonneg ee.1]
    calc |10000*(basisV i.val j.val:ℝ)| * e ≤ |10000*(basisV i.val j.val:ℝ)| * 1 :=
           mul_le_mul_of_nonneg_left ee.2.le (abs_nonneg _)
         _ < (denom:ℝ) := by rw [mul_one]; exact abs_lt.mpr ⟨vL,vU⟩
  let w := 10000*(Real.sqrt 5*value i.val + value j.val)-(grid i.val j.val : ℝ)
  have ident : (denom:ℝ)*w = (scaledNum i.val j.val:ℝ)-(denom:ℝ)*(grid i.val j.val:ℝ)
        + 10000*(basisV i.val j.val:ℝ)*e := by
    dsimp only [w,e]
    rw [basis_value]
    unfold scaledNum
    push_cast
    ring
  have bot : (denom:ℝ)*(-2) < (denom:ℝ)*w := by linarith only [ident,(abs_lt.mp pm).1,fL,dp]
  have top : (denom:ℝ)*w < (denom:ℝ)*2 := by linarith only [ident,(abs_lt.mp pm).2,fU]
  exact abs_lt.mpr ⟨(mul_lt_mul_iff_right₀ dp).mp bot,(mul_lt_mul_iff_right₀ dp).mp top⟩

#print axioms exact_bracket
#print axioms phi_within_unit
#print axioms grid_error
end A154258.SevenGrid
