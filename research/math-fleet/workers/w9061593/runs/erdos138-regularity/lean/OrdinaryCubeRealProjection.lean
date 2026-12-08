import PhysicalBoxAverage
import BoxSingleDiagonal

namespace E138Regularity.Higher
open Finset Complex
open scoped BigOperators ComplexConjugate
open Classical

private theorem iter_conj_sum (n:ℕ) (z w:ℂ) :
    ((fun x:ℂ=>conj x)^[n]) (z+w)=((fun x:ℂ=>conj x)^[n]) z+((fun x:ℂ=>conj x)^[n]) w := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

private theorem iter_conj_product (n:ℕ) (z w:ℂ) :
    ((fun x:ℂ=>conj x)^[n]) (z*w)=((fun x:ℂ=>conj x)^[n]) z*((fun x:ℂ=>conj x)^[n]) w := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [Function.iterate_succ_apply',ih,map_mul]

private theorem iter_conj_abs (n:ℕ) (z:ℂ) : ‖((fun x:ℂ=>conj x)^[n]) z‖=‖z‖ := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [Function.iterate_succ_apply',Complex.norm_conj,ih]

theorem signed_box_expansion {m:ℕ} (f g:(Fin m→Bool)→ℂ) :
    signedVertexProduct m (fun v=>f v+g v)=∑ S:Finset (Fin m→Bool),
      signedVertexProduct m (fun v=>if v∈S then f v else g v) := by
  classical
  let F:=fun v:Fin m→Bool=>((fun x:ℂ=>conj x)^[lowerVertexCount v]) (f v)
  let G:=fun v:Fin m→Bool=>((fun x:ℂ=>conj x)^[lowerVertexCount v]) (g v)
  rw [signed_product_as_univ]
  simp only [iter_conj_sum]
  change (∏v,F v+G v)=_
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro S _
  rw [signed_product_as_univ]
  have choose (v:Fin m→Bool) : ((fun x:ℂ=>conj x)^[lowerVertexCount v]) (if v∈S then f v else g v)=
      if v∈S then F v else G v := by by_cases hv:v∈S <;> simp [hv,F,G]
  simp_rw [choose]
  rw [Finset.prod_ite]
  have A : (univ.filter (fun v:Fin m→Bool=>v∈S))=S := by ext v;simp
  have B : (univ.filter (fun v:Fin m→Bool=>v∉S))=Sᶜ := by ext v;simp
  rw [A,B]

noncomputable def diagonalBox {m:ℕ} {X:Type*} [Fintype X] (f:(Fin m→X)→ℂ) : ℂ :=
  endpointBoxAverage (fun _ : Fin m→Bool=>f)

theorem unit_rotation_diagonal {m:ℕ} {X:Type*} [Fintype X] (f:(Fin m→X)→ℂ)
    (c:ℂ) (unit:‖c‖=1) : ‖diagonalBox (fun z=>c*f z)‖=‖diagonalBox f‖ := by
  let a:=∏ v:Fin m→Bool,((fun x:ℂ=>conj x)^[lowerVertexCount v]) c
  have normA:‖a‖=1:=by simp [a,norm_prod,iter_conj_abs,unit]
  have product (l r:Fin m→X) :
      boxVertexProduct (fun (_:Fin m→Bool) z=>c*f z) l r=
        a*boxVertexProduct (fun _:Fin m→Bool=>f) l r := by
    simp only [boxVertexProduct,signed_product_as_univ,iter_conj_product,prod_mul_distrib,a]
  unfold diagonalBox endpointBoxAverage
  simp_rw [product]
  rw [←Finset.mul_expect,norm_mul,normA,one_mul]

/-- Multilinear expansion and reflection bound any complex diagonal box
by the larger diagonal for either summand, with an explicit term count. -/
theorem diagonal_two_part {m:ℕ} {X:Type*} [Fintype X] (f g:(Fin (m+1)→X)→ℂ) :
    ‖diagonalBox (fun z=>f z+g z)‖≤
      (2:ℝ)^(2^(m+1):ℕ)*max ‖diagonalBox f‖ ‖diagonalBox g‖ := by
  classical
  let H (S:Finset (Fin (m+1)→Bool)) (v:Fin (m+1)→Bool) (z:Fin (m+1)→X):=
    if v∈S then f z else g z
  have expansion : diagonalBox (fun z=>f z+g z)=∑ S,endpointBoxAverage (H S) := by
    unfold diagonalBox endpointBoxAverage
    simp only [boxVertexProduct,signed_box_expansion]
    apply Finset.expect_sum_comm
  have bound (S:Finset (Fin (m+1)→Bool)) :
      ‖endpointBoxAverage (H S)‖≤max ‖diagonalBox f‖ ‖diagonalBox g‖ := by
    obtain ⟨v,le⟩:=box_single_diagonal (H S)
    by_cases hv:v∈S
    · have ev : H S v=f := by funext z;simp [H,hv]
      rw [ev] at le
      exact le.trans (le_max_left _ _)
    · have ev : H S v=g := by funext z;simp [H,hv]
      rw [ev] at le
      exact le.trans (le_max_right _ _)
  rw [expansion]
  calc
    _ ≤ ∑ S,‖endpointBoxAverage (H S)‖ := norm_sum_le _ _
    _ ≤ ∑ _S:Finset (Fin (m+1)→Bool),max ‖diagonalBox f‖ ‖diagonalBox g‖ :=
      sum_le_sum (fun S _=>bound S)
    _ = _ := by simp

/-- At least one genuine real or imaginary projection retains the
ordinary Gowers energy up to the explicit factor 2^(2^degree). -/
theorem ordinary_energy_real_or_imag {m:ℕ} {G:Type*} [AddCommGroup G] [Fintype G] (f:G→ℂ) :
    ∃ π:ℂ→ℝ,(π=Complex.re ∨ π=Complex.im) ∧
      ‖𝔼 x:G,𝔼 h:Fin (m+1)→G,physicalCubeProduct (fun _:Fin (m+1)→Bool=>f) x h‖≤
        (2:ℝ)^(2^(m+1):ℕ)*
          ‖𝔼 x:G,𝔼 h:Fin (m+1)→G,physicalCubeProduct (fun (_:Fin (m+1)→Bool) z=>(π (f z):ℂ)) x h‖ := by
  let A:=fun z:Fin (m+1)→G=>((f (∑i,z i)).re:ℂ)
  let B:=fun z:Fin (m+1)→G=>((f (∑i,z i)).im:ℂ)
  have direct (z:Fin (m+1)→G) : A z+Complex.I*B z=f (∑i,z i) := by
    simpa only [A,B,mul_comm Complex.I] using Complex.re_add_im (f (∑i,z i))
  have estimate:=diagonal_two_part A (fun z=>Complex.I*B z)
  simp_rw [direct] at estimate
  rw [unit_rotation_diagonal B Complex.I Complex.norm_I] at estimate
  by_cases order:‖diagonalBox A‖≤‖diagonalBox B‖
  · rw [max_eq_right order] at estimate
    refine ⟨Complex.im,Or.inr rfl,?_⟩
    simpa only [A,B,diagonalBox,endpoint_average_as_physical_cube] using estimate
  · rw [max_eq_left (le_of_not_ge order)] at estimate
    refine ⟨Complex.re,Or.inl rfl,?_⟩
    simpa only [A,B,diagonalBox,endpoint_average_as_physical_cube] using estimate

end E138Regularity.Higher
