import TrueRankStepCoordinateError

namespace E138Regularity.Higher
open Finset Matrix
open scoped BigOperators

/-- Iterate the original-row square/cube descent. The remaining
independent-row dimension, rather than the number of coordinate tests,
controls the number of scale losses. -/
theorem actual_rank_induction_power_return (d Q D t h : ℕ) (dp : 0<d) (qp : 0<Q)
    (sizeD : 2^100≤D) (degree : t+1=2 ∨ t+1=3) :
    let L := 8*Q
    let m := 16*d^2*L
    let W := m*L
    2*W^d≤D → (∀ j≤d, j.factorial*W^j≤D) →
    ∀ (r : ℕ) (A : Matrix (Fin r) (Fin d) ℤ) (u : Fin d → ℝ),
      d≤r+h → LinearIndependent ℝ (A.map (Int.castRingHom ℝ)).row →
      (∀ i j, |A i j|≤(W:ℤ)) → u ∈ originalIntegerRowKernel A →
      ∃ n : ℕ, 0<n ∧ n≤(D^64)^(h+1) ∧ ∃ z : Fin d → ℤ,
        ∀ i, |(n:ℝ)^(t+1)*u i-(z i:ℝ)|≤(2*(Q:ℝ))⁻¹+(h:ℝ)*(D:ℝ)⁻¹ := by
  intro L m W filterHeight cofHeight
  have Dp : 0<D := lt_of_lt_of_le (by decide) sizeD
  have D1 : 1≤D := Dp
  have bs : 1≤D^64 := by positivity
  have tmax : t≤2 := by omega
  induction h using Nat.strong_induction_on with
  | h h prior =>
    intro r A u room free bound inside
    let N := (D^64)^(h+1)
    have capN : 2^60*D^20≤N := calc
      _ ≤ D*D^20 := Nat.mul_le_mul_right _ (le_trans (by decide : 2^60≤2^100) sizeD)
      _ = D^21 := by ring
      _ ≤ D^64 := Nat.pow_le_pow_right D1 (by decide)
      _ = (D^64)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right bs (by omega)
    rcases actual_ambient_square_cube_state_step A u dp qp sizeD capN degree free inside
        bound filterHeight cofHeight with hit | step
    · obtain ⟨j,hj,near⟩ := hit
      refine ⟨j+1,Nat.succ_pos _,mem_range.mp hj,fun i => round (((j:ℝ)+1)^(t+1)*u i),?_⟩
      intro i
      have cost : 0≤(h:ℝ)*(D:ℝ)⁻¹ := by positivity
      simpa only [Nat.cast_add,Nat.cast_one] using
        ((near i).le.trans (le_add_of_nonneg_right cost))
    · obtain ⟨k,v,g,q,a,child,linear,maxRow,rankRoom,here,bpos,bcap,vcap,err,formula⟩ := step
      have hp : 0<h := by omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      let M := (D^64)^(j+1)
      let b := q*g
      have scale : N=M*D^64 := by change (D^64)^((j+1)+1)=_; rw [pow_succ]
      have enough : d≤r+1+j := by omega
      obtain ⟨n,np,short,z,hit⟩ := prior j (by omega) (r+1) (Fin.cons k A) child enough linear maxRow here
      have bRoom : b≤D^64 := bcap.trans (Nat.pow_le_pow_right D1 (by decide))
      have nMax : b*n≤N := by rw [scale,mul_comm b n]; exact Nat.mul_le_mul short bRoom
      let x := (q:ℝ)*(∑ i,(k i:ℝ)*u i)-(a:ℝ)
      have err' : ((M*D^64:ℕ):ℝ)^(t+1)*|x|≤(D:ℝ)^33 := by rw [←scale]; exact err
      have budget (i : Fin d) : (n:ℝ)^(t+1)*|((b:ℝ)^t*x)*(v i:ℝ)|≤(D:ℝ)⁻¹ :=
        true_rank_step_coordinate_error D M n b t (v i:ℝ) x Dp short bcap tmax (vcap i) err'
      obtain ⟨Z,lift⟩ := ambient_cofactor_lifts_integer_hit u child v b n t a
        ((b:ℝ)^t*x) (D:ℝ)⁻¹ ((2*(Q:ℝ))⁻¹+(j:ℝ)*(D:ℝ)⁻¹) formula budget z hit
      refine ⟨b*n,Nat.mul_pos bpos np,nMax,Z,fun i => (lift i).trans_eq ?_⟩
      push_cast
      ring

end E138Regularity.Higher
