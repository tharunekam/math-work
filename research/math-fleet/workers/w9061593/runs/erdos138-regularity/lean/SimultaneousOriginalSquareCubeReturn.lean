import ActualRankInductionPowerReturn

namespace E138Regularity.Higher
open Finset Matrix
open scoped BigOperators

private theorem bounded_physical_factorial (d j : ℕ) (hj : j≤d) : j.factorial≤(d+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ,pow_succ,mul_comm ((d+1)^j)]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

/-- One explicitly chosen height simultaneously pays for every
original Fourier word, every cofactor minor and the final accumulated
coordinate error. -/
theorem original_power_return_height (d Q : ℕ) (dp : 0<d) (qp : 0<Q) :
    let L := 8*Q
    let m := 16*d^2*L
    let W := m*L
    let D := (2^100*(d+1)*W)^(d+1)
    2^100≤D ∧ 2*W^d≤D ∧ (∀ j≤d, j.factorial*W^j≤D) ∧ 2*d*Q≤D := by
  intro L m W D
  have wp : 0<W := by dsimp only [W,m,L]; positivity
  let B := 2^100*(d+1)*W
  have two : 2^100≤B := by
    change 2^100≤2^100*(d+1)*W
    have a : 2^100≤2^100*(d+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact a.trans (Nat.le_mul_of_pos_right _ wp)
  have bp : 1≤B := (by decide : 1≤2^100).trans two
  have b2 : 2≤B := (by decide : 2≤2^100).trans two
  have wb : W≤B := by
    change W≤2^100*(d+1)*W
    rw [mul_comm]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (by omega))
  have BD : B≤D := calc
    _ = B^1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right bp (by omega)
  have dW : (d+1)*W≤B := by
    dsimp only [B]
    rw [Nat.mul_assoc,mul_comm (2^100)]
    exact Nat.le_mul_of_pos_right _ (by decide)
  refine ⟨two.trans BD,?_,?_,?_⟩
  · calc
      _ ≤ B*B^d := Nat.mul_le_mul b2 (Nat.pow_le_pow_left wb d)
      _ = D := by change B*B^d=B^(d+1); rw [pow_succ,mul_comm]
  · intro j hj
    calc
      _ ≤ (d+1)^j*W^j := Nat.mul_le_mul_right _ (bounded_physical_factorial d j hj)
      _ = ((d+1)*W)^j := (mul_pow _ _ _).symm
      _ ≤ B^j := Nat.pow_le_pow_left dW j
      _ ≤ D := Nat.pow_le_pow_right bp (by omega)
  · let x := d*Q
    have xp : 0<x := Nat.mul_pos dp qp
    have square : x≤x^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right x xp
    have ww : W=1024*x^2 := by dsimp only [W,m,L,x]; ring
    have lower : 2*d*Q≤W := by
      rw [ww]
      change 2*d*Q≤1024*(d*Q)^2
      dsimp only [x] at square
      nlinarith only [square,Nat.zero_le ((d*Q)^2)]
    exact lower.trans (wb.trans BD)

/-- Quantitative simultaneous square and cube recurrence with one
positive integer for every original coordinate. Its logarithmic horizon
is quadratic in dimension, up to the logarithm of the explicit height. -/
theorem simultaneous_original_square_cube_return (d Q s : ℕ) (dp : 0<d) (qp : 0<Q)
    (degree : s=2 ∨ s=3) (u : Fin d → ℝ) :
    let L := 8*Q
    let W := (16*d^2*L)*L
    let D := (2^100*(d+1)*W)^(d+1)
    ∃ n : ℕ, 0<n ∧ n≤(D^64)^(d+1) ∧ ∃ z : Fin d → ℤ,
      ∀ i, |(n:ℝ)^s*u i-(z i:ℝ)|≤(Q:ℝ)⁻¹ := by
  intro L W D
  obtain ⟨sizeD,height,cofs,accum⟩ := original_power_return_height d Q dp qp
  let t := s-1
  have eq : t+1=s := by dsimp only [t]; omega
  have deg : t+1=2 ∨ t+1=3 := by rwa [eq]
  let A : Matrix (Fin 0) (Fin d) ℤ := 0
  have free : LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row := linearIndependent_empty_type
  have inside : u ∈ originalIntegerRowKernel A :=
    (mem_original_integer_row_kernel A u).mpr (fun i => i.elim0)
  obtain ⟨n,np,short,z,hit⟩ := actual_rank_induction_power_return d Q D t d dp qp sizeD deg height cofs
    0 A u (by omega) free (fun i => i.elim0) inside
  have qr : 0<(Q:ℝ) := by exact_mod_cast qp
  have Dr : 0<(D:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2^100) sizeD)
  have budget : (d:ℝ)*(D:ℝ)⁻¹≤(2*(Q:ℝ))⁻¹ := by
    rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ Dr (by positivity)]
    have acc : 2*(d:ℝ)*(Q:ℝ)≤D := by exact_mod_cast accum
    nlinarith only [acc]
  have two : (2*(Q:ℝ))⁻¹+(2*(Q:ℝ))⁻¹=(Q:ℝ)⁻¹ := by field_simp [qr.ne']
  refine ⟨n,np,short,z,fun i => ?_⟩
  rw [←eq]
  exact (hit i).trans ((add_le_add_left budget _).trans_eq two)

end E138Regularity.Higher
