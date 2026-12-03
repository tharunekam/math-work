import GaugeDefs

noncomputable section
namespace MO387302.Gauge
open Matrix
open scoped Matrix


variable {n : ℕ}

def strictPart (B : M n) : M n := fun i j => if j < i then B i j else 0

theorem strictPart_lower (B : M n) : (strictPart B).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp [strictPart, not_lt_of_ge hij.le]

theorem residual_upper (B : M n) : (B - strictPart B).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [strictPart, hij]

private theorem diag_lower_mul {P Q : M n}
    (hP : P.IsLowerTriangular) (hQ : Q.IsLowerTriangular) (i : Fin n) :
    (P * Q) i i = P i i * Q i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj|hj
    · rw [hQ (show j < i from hj), mul_zero]
    · rw [hP (show i < j from hj), zero_mul]
  · simp

private theorem diag_upper_mul {P Q : M n}
    (hP : P.IsUpperTriangular) (hQ : Q.IsUpperTriangular) (i : Fin n) :
    (P * Q) i i = P i i * Q i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj|hj
    · rw [hP (show j < i from hj), zero_mul]
    · rw [hQ (show i < j from hj), mul_zero]
  · simp

private theorem tri_smul {α : Type*} [LT α] {f : Fin n → α} {X : M n}
    (h : X.BlockTriangular f) (a : ℝ) : (a • X).BlockTriangular f := by
  intro i j hij
  simp [h hij]

/-- A triangular split with an arbitrarily prescribed lower diagonal. -/
theorem solve_channel (P Q : M n) (hp : IsUnit P) (hq : IsUnit Q)
    (hpl : P.IsLowerTriangular) (hqu : Q.IsUpperTriangular) (a b : ℝ) :
    ∃ L U : M n, L.IsLowerTriangular ∧ U.IsUpperTriangular ∧
      (∀ i, L i i = b) ∧ (∀ i, U i i = a * (P⁻¹ * Q⁻¹) i i - b) ∧
      L * (P * Q) + (P * Q) * U = a • (1 : M n) := by
  classical
  let _ : Invertible P := hp.invertible
  let _ : Invertible Q := hq.invertible
  have hpi := blockTriangular_inv_of_blockTriangular hpl
  have hqi := blockTriangular_inv_of_blockTriangular hqu
  let B := a • (P⁻¹ * Q⁻¹)
  let D := strictPart B + b • (1 : M n)
  let E := (B - strictPart B) - b • (1 : M n)
  have hD : D.IsLowerTriangular :=
    (strictPart_lower B).add (tri_smul (blockTriangular_one (b := OrderDual.toDual)) b)
  have hE : E.IsUpperTriangular :=
    (residual_upper B).sub (tri_smul (blockTriangular_one (b := id)) b)
  refine ⟨P * D * P⁻¹, Q⁻¹ * E * Q, (hpl.mul hD).mul hpi, (hqi.mul hE).mul hqu, ?_, ?_, ?_⟩
  · intro i
    have h : P i i * P⁻¹ i i = 1 := by
      rw [← diag_lower_mul hpl hpi, Matrix.mul_inv_of_invertible]
      simp
    rw [diag_lower_mul (hpl.mul hD) hpi, diag_lower_mul hpl hD]
    simp [D, strictPart]
    linear_combination b * h
  · intro i
    have h : Q⁻¹ i i * Q i i = 1 := by
      rw [← diag_upper_mul hqi hqu, Matrix.inv_mul_of_invertible]
      simp
    rw [diag_upper_mul (hqi.mul hE) hqu, diag_upper_mul hqi hE]
    simp [E, B, strictPart]
    linear_combination (a * (P⁻¹ * Q⁻¹) i i - b) * h
  · calc
      P * D * P⁻¹ * (P * Q) + P * Q * (Q⁻¹ * E * Q) = P * (D + E) * Q := by
        simp only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
          Matrix.mul_inv_cancel_left_of_invertible, Matrix.add_mul, Matrix.mul_add]
      _ = a • (1 : M n) := by
        have hDE : D + E = B := by dsimp [D, E]; abel
        rw [hDE]
        simp only [B, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
          Matrix.mul_inv_of_invertible, Matrix.one_mul, Matrix.inv_mul_of_invertible]

/-- The homogeneous solution that transfers one lower factor to the other. -/
theorem cross_channel (P Q S T : M n) (hq : IsUnit Q) (hs : IsUnit S)
    (hadd : P * Q + S * T = (2 : ℝ) • (1 : M n)) (a b : ℝ) :
    (a • (1 : M n) + b • (P * S⁻¹)) * (S * T) +
      (P * Q) * (a • (1 : M n) - b • (Q⁻¹ * T)) =
        (2 * a) • (1 : M n) := by
  let _ : Invertible Q := hq.invertible
  let _ : Invertible S := hs.invertible
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
    Matrix.mul_inv_cancel_left_of_invertible]
  calc
    a • (S * T) + b • (P * T) + (a • (P * Q) - b • (P * T)) =
        a • (P * Q + S * T) := by rw [smul_add]; abel
    _ = (2 * a) • (1 : M n) := by rw [hadd, smul_smul, mul_comm a]


private theorem pivot_middle (P Q : M n) (d : Fin n → ℝ) (i : Fin n) :
    (P⁻¹ * (diagonal d * Qᵀ)⁻¹) i i = (Q⁻¹ * (diagonal d * Pᵀ)⁻¹) i i := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    ← Matrix.transpose_nonsing_inv, Matrix.inv_diagonal, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_diagonal, Matrix.mul_diagonal]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem inv_diag_lower {P : M n} (hp : IsUnit P) (hl : P.IsLowerTriangular)
    (hd : ∀ i, P i i = 1) (i : Fin n) : P⁻¹ i i = 1 := by
  let _ : Invertible P := hp.invertible
  have := diag_lower_mul hl (blockTriangular_inv_of_blockTriangular hl) i
  simpa [hd] using this.symm

private theorem inv_diag_upper {P : M n} (hp : IsUnit P) (hu : P.IsUpperTriangular)
    (i : Fin n) : P⁻¹ i i * P i i = 1 := by
  let _ : Invertible P := hp.invertible
  rw [← diag_upper_mul (blockTriangular_inv_of_blockTriangular hu) hu, Matrix.inv_mul_of_invertible]
  simp

/-- Channel equations and the two analytic data retained after solving them. -/
structure ChannelData (A P Q : M n) where
  L : Channels n
  U : Channels n
  lower : ∀ s t, (L s t).IsLowerTriangular
  upper : ∀ s t, (U s t).IsUpperTriangular
  lowerDiag : ∀ i, !![L 0 0 i i, L 0 1 i i; L 1 0 i i, L 1 1 i i] =
      (!![-9/40, -3/40; 27/40, 9/40] : Matrix (Fin 2) (Fin 2) ℝ)
  upperDiag : ∀ i, 3 * (U 0 0 i i - U 1 1 i i) + 9 * U 1 0 i i - U 0 1 i i = 0
  compression : L 1 0 = (6/25 : ℝ) • (1 : M n) + (87/200 : ℝ) • (Q * P⁻¹)
  equation : L * diagonal ![1+A, 1-A] + diagonal ![1+A, 1-A] * U =
      (!![(16/25 : ℝ) • (1 : M n), (-12/25 : ℝ) • (1 : M n);
        (12/25 : ℝ) • (1 : M n), (16/25 : ℝ) • (1 : M n)] : Channels n)

theorem make_channels (A P Q : M n) (d : Fin n → ℝ)
    (hp : IsUnit P) (hq : IsUnit Q) (hd : IsUnit (diagonal d))
    (hlp : P.IsLowerTriangular) (hlq : Q.IsLowerTriangular)
    (hdp : ∀ i, P i i = 1) (hdq : ∀ i, Q i i = 1)
    (hplus : 1 + A = P * (diagonal d * Qᵀ))
    (hminus : 1 - A = Q * (diagonal d * Pᵀ)) : Nonempty (ChannelData A P Q) := by
  let V := diagonal d * Qᵀ
  let W := diagonal d * Pᵀ
  have hv : IsUnit V := hd.mul ((Matrix.isUnit_transpose _).mpr hq)
  have hw : IsUnit W := hd.mul ((Matrix.isUnit_transpose _).mpr hp)
  have hvu : V.IsUpperTriangular := (blockTriangular_diagonal (b := id) d).mul
    (fun i j h => hlq (show j < i from h))
  have hwu : W.IsUpperTriangular := (blockTriangular_diagonal (b := id) d).mul
    (fun i j h => hlp (show j < i from h))
  let _ : Invertible P := hp.invertible
  let _ : Invertible Q := hq.invertible
  let _ : Invertible V := hv.invertible
  let _ : Invertible W := hw.invertible
  have hvd (i : Fin n) : V i i = W i i := by simp [V, W, diagonal_mul, hdp, hdq]
  obtain ⟨Lp, Up, hl1, hu1, dlp, dup, eqp⟩ := solve_channel P V hp hv hlp hvu (16/25) (-9/40)
  obtain ⟨Lm, Um, hl2, hu2, dlm, dum, eqm⟩ := solve_channel Q W hq hw hlq hwu (16/25) (9/40)
  let L12 := (-6/25 : ℝ) • (1 : M n) + (33/200 : ℝ) • (P * Q⁻¹)
  let L21 := (6/25 : ℝ) • (1 : M n) + (87/200 : ℝ) • (Q * P⁻¹)
  let U12 := (-6/25 : ℝ) • (1 : M n) - (33/200 : ℝ) • (V⁻¹ * W)
  let U21 := (6/25 : ℝ) • (1 : M n) - (87/200 : ℝ) • (W⁻¹ * V)
  have hup : P * V + Q * W = (2 : ℝ) • (1 : M n) := by
    change P * (diagonal d * Qᵀ) + Q * (diagonal d * Pᵀ) = _
    rw [← hplus, ← hminus, two_smul]; abel
  have hlo (c : ℝ) : (c • (1 : M n)).IsLowerTriangular :=
    tri_smul (blockTriangular_one (b := OrderDual.toDual)) c
  have hupper (c : ℝ) : (c • (1 : M n)).IsUpperTriangular :=
    tri_smul (blockTriangular_one (b := id)) c
  have l12 : L12.IsLowerTriangular := (hlo _).add (tri_smul
    (hlp.mul (blockTriangular_inv_of_blockTriangular hlq)) _)
  have l21 : L21.IsLowerTriangular := (hlo _).add (tri_smul
    (hlq.mul (blockTriangular_inv_of_blockTriangular hlp)) _)
  have u12 : U12.IsUpperTriangular := (hupper _).sub (tri_smul
    ((blockTriangular_inv_of_blockTriangular hvu).mul hwu) _)
  have u21 : U21.IsUpperTriangular := (hupper _).sub (tri_smul
    ((blockTriangular_inv_of_blockTriangular hwu).mul hvu) _)
  refine ⟨⟨!![Lp,L12; L21,Lm], !![Up,U12; U21,Um], ?_, ?_, ?_, ?_, rfl, ?_⟩⟩
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact hl1 | exact hl2 | exact l12 | exact l21
  · intro i j; fin_cases i <;> fin_cases j <;> first | exact hu1 | exact hu2 | exact u12 | exact u21
  · intro i
    ext s t
    fin_cases s <;> fin_cases t <;>
      norm_num [L12, L21, dlp, dlm, diag_lower_mul hlq (blockTriangular_inv_of_blockTriangular hlp),
        diag_lower_mul hlp (blockTriangular_inv_of_blockTriangular hlq), hdp, hdq,
        inv_diag_lower hp hlp hdp, inv_diag_lower hq hlq hdq]
  · intro i
    have h12 : (V⁻¹ * W) i i = 1 := by
      rw [diag_upper_mul (blockTriangular_inv_of_blockTriangular hvu) hwu, ← hvd]
      exact inv_diag_upper hv hvu i
    have h21 : (W⁻¹ * V) i i = 1 := by
      rw [diag_upper_mul (blockTriangular_inv_of_blockTriangular hwu) hvu, hvd]
      exact inv_diag_upper hw hwu i
    have heq : (P⁻¹ * V⁻¹) i i = (Q⁻¹ * W⁻¹) i i := pivot_middle P Q d i
    norm_num [U12, U21, dup, dum, h12, h21, heq]
  · have e12 := cross_channel P V Q W hv hq hup (-6/25) (33/200)
    have e21 := cross_channel Q W P V hw hp (add_comm (Q*W) (P*V) ▸ hup) (6/25) (87/200)
    change 1+A = P*V at hplus
    change 1-A = Q*W at hminus
    ext s t : 1
    fin_cases s <;> fin_cases t <;> simp [Matrix.vecMul_diagonal, Matrix.diagonal_mul, hplus, hminus]
    · exact eqp
    · simpa only [show (2:ℝ)*(-6/25) = -12/25 by norm_num] using e12
    · simpa only [show (2:ℝ)*(6/25) = 12/25 by norm_num] using e21
    · exact eqm


abbrev Colors := Matrix (Fin 2) (Fin 2) ℝ

def liftColor (n : ℕ) (R : Colors) : Channels n := fun s t => R s t • (1 : M n)
def cell (Z : Channels n) (i j : Fin n) : Colors := fun s t => Z s t i j
def colorR : Colors := !![3,1;-1,3]
def colorT : Colors := !![3,-1;1,3]

private theorem rot_as_lift : rot n = liftColor n colorR := by
  ext s t : 1
  fin_cases s <;> fin_cases t <;>
    norm_num [rot, liftColor, colorR, ← Algebra.algebraMap_eq_smul_one] <;>
    exact (map_natCast (algebraMap ℝ (M n)) 3).symm

private theorem rotT_as_lift : rotT n = liftColor n colorT := by
  ext s t : 1
  fin_cases s <;> fin_cases t <;>
    norm_num [rotT, liftColor, colorT, ← Algebra.algebraMap_eq_smul_one] <;>
    exact (map_natCast (algebraMap ℝ (M n)) 3).symm

private theorem cell_left (Z : Channels n) (R : Colors) (i j : Fin n) :
    cell (liftColor n R * Z) i j = R * cell Z i j := by
  ext s t
  change (∑ k, (R s k • (1 : M n)) * Z k t) i j = ∑ k, R s k * Z k t i j
  simp [Fin.sum_univ_two]

private theorem cell_right (Z : Channels n) (R : Colors) (i j : Fin n) :
    cell (Z * liftColor n R) i j = cell Z i j * R := by
  ext s t
  change (∑ k, Z s k * (R k t • (1 : M n))) i j = ∑ k, Z s k i j * R k t
  simp [Fin.sum_univ_two, mul_comm]

private theorem cell_smul (Z : Channels n) (a : ℝ) (i j : Fin n) :
    cell (a • Z) i j = a • cell Z i j := rfl

theorem cell_mixL (Z : Channels n) (i j : Fin n) :
    cell (mixL Z) i j = (1/10 : ℝ) • (colorR * cell Z i j * colorT) := by
  rw [mixL, cell_smul, rot_as_lift, rotT_as_lift, cell_right, cell_left]

theorem cell_mixU (Z : Channels n) (i j : Fin n) :
    cell (mixU Z) i j = (1/10 : ℝ) • (colorT * cell Z i j * colorR) := by
  rw [mixU, cell_smul, rot_as_lift, rotT_as_lift, cell_right, cell_left]

private theorem data_lower_cell {A P Q : M n} (h : ChannelData A P Q) (i : Fin n) :
    cell (mixL h.L) i i = (!![0,0;3/4,0] : Colors) := by
  have hd : cell h.L i i = (!![-9/40,-3/40;27/40,9/40] : Colors) := by
    rw [← h.lowerDiag i]
    ext s t
    fin_cases s <;> fin_cases t <;> rfl
  rw [cell_mixL, hd]
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [colorR, colorT, Matrix.mul_apply, Fin.sum_univ_two]

private theorem data_upper_cell {A P Q : M n} (h : ChannelData A P Q) (i : Fin n) :
    cell (mixU h.U) i i 1 0 = 0 := by
  rw [cell_mixU]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [colorR, colorT, cell]
  linear_combination h.upperDiag i

private theorem index_le {i j : Fin n} {s t : Fin 2}
    (h : indexEquiv n (s,i) ≤ indexEquiv n (t,j)) : i < j ∨ i = j ∧ s ≤ t := by
  change s.val + 2*i.val ≤ t.val + 2*j.val at h
  by_cases hij : i.val < j.val
  · exact .inl hij
  · right
    have hs := s.isLt
    have ht := t.isLt
    refine ⟨Fin.ext (by omega), ?_⟩
    change s.val ≤ t.val
    omega

theorem strict_physical_lower {A P Q : M n} (h : ChannelData A P Q) :
    ∀ a b, a ≤ b → flatten (mixL h.L) a b = 0 := by
  intro a b
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective b
  intro hab
  rw [flatten_entry]
  change cell (mixL h.L) i j s t = 0
  rcases index_le hab with hij | ⟨rfl,hst⟩
  · have hz : cell h.L i j = 0 := by ext u v; exact h.lower u v hij
    simp [cell_mixL, hz]
  · rw [data_lower_cell h]
    fin_cases s <;> fin_cases t <;> first | rfl | norm_num at hst

theorem physical_upper {A P Q : M n} (h : ChannelData A P Q) :
    (flatten (mixU h.U)).IsUpperTriangular := by
  intro a b
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective b
  intro hab
  rw [flatten_entry]
  change cell (mixU h.U) i j s t = 0
  rcases index_le (le_of_lt hab) with hji | ⟨rfl,hts⟩
  · have hz : cell h.U i j = 0 := by ext u v; exact h.upper u v hji
    simp [cell_mixU, hz]
  · have hne : t ≠ s := by
      intro he
      subst t
      exact (lt_irrefl _ hab)
    have hlt := lt_of_le_of_ne hts hne
    have hs : s = 1 := Fin.ext (by
      have := s.isLt
      change t.val < s.val at hlt
      change s.val = 1
      omega)
    have ht : t = 0 := Fin.ext (by
      change t.val < s.val at hlt
      rw [hs] at hlt
      change t.val < 1 at hlt
      change t.val = 0
      omega)
    subst s
    subst t
    exact data_upper_cell h _

theorem coupled_skew {A : M n} (ha : A.transpose = -A) :
    (flatten (coupled A)).transpose = -flatten (coupled A) := by
  ext a b
  obtain ⟨⟨s,i⟩,rfl⟩ := (indexEquiv n).surjective a
  obtain ⟨⟨t,j⟩,rfl⟩ := (indexEquiv n).surjective b
  have hij : A j i = -A i j := congrFun (congrFun ha i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, flatten_entry]
  fin_cases s <;> fin_cases t <;>
    simp [coupled, hij, Matrix.one_apply, eq_comm] <;> split <;> norm_num


private theorem eq_by_cell {Z W : Channels n} (h : ∀ i j, cell Z i j = cell W i j) : Z = W := by
  ext s t i j
  exact congrFun (congrFun (h i j) s) t

private theorem cell_lift (R : Colors) (i j : Fin n) :
    cell (liftColor n R) i j = if i = j then R else 0 := by
  ext s t
  by_cases h : i = j <;> simp [cell, liftColor, h]

private theorem cell_one (i j : Fin n) :
    cell (1 : Channels n) i j = if i = j then 1 else 0 := by
  ext s t
  by_cases h : i = j <;> by_cases hst : s = t <;> simp [cell, Matrix.one_apply, h, hst]

theorem rotT_rot (n : ℕ) : rotT n * rot n = (10 : ℝ) • 1 := by
  apply eq_by_cell
  intro i j
  rw [rotT_as_lift, rot_as_lift, cell_left, cell_lift, cell_smul, cell_one]
  by_cases h : i = j
  · simp only [h, if_true]
    ext s t
    fin_cases s <;> fin_cases t <;> norm_num [colorT, colorR, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [h]

theorem rot_rotT (n : ℕ) : rot n * rotT n = (10 : ℝ) • 1 := by
  apply eq_by_cell
  intro i j
  rw [rotT_as_lift, rot_as_lift, cell_left, cell_lift, cell_smul, cell_one]
  by_cases h : i = j
  · simp only [h, if_true]
    ext s t
    fin_cases s <;> fin_cases t <;> norm_num [colorT, colorR, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [h]

private theorem factor_coupled (A : M n) :
    1 + coupled A = (1/8 : ℝ) •
      (rot n * diagonal ![1+A,1-A] * rot n) := by
  apply eq_by_cell
  intro i j
  rw [rot_as_lift, cell_smul, cell_right, cell_left]
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    by_cases he : i = j <;>
    norm_num [cell,coupled,colorR,Matrix.one_apply,Matrix.diagonal, he] <;> ring

private theorem untwist_target (n : ℕ) :
    (1/8 : ℝ) • (rot n *
      (!![(16/25 : ℝ) • (1 : M n), (-12/25 : ℝ) • (1 : M n);
        (12/25 : ℝ) • (1 : M n), (16/25 : ℝ) • (1 : M n)] : Channels n) * rot n) = 1 := by
  apply eq_by_cell
  intro i j
  rw [rot_as_lift, cell_smul, cell_right, cell_left, cell_one]
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    by_cases he : i = j <;>
    norm_num [cell,colorR,Matrix.one_apply, he]

theorem gauge_equation {A P Q : M n} (h : ChannelData A P Q) :
    flatten (mixL h.L) * (1 + flatten (coupled A)) +
      (1 + flatten (coupled A)) * flatten (mixU h.U) = 1 := by
  have key (B : Channels n) : rotT n * (rot n * B) = (10:ℝ) • B := by
    rw [← Matrix.mul_assoc, rotT_rot, Matrix.smul_mul, Matrix.one_mul]
  have key' (B : Channels n) : rot n * (rotT n * B) = (10:ℝ) • B := by
    rw [← Matrix.mul_assoc, rot_rotT, Matrix.smul_mul, Matrix.one_mul]
  have eqn : mixL h.L * (1+coupled A) + (1+coupled A)*mixU h.U =
      (1/8 : ℝ) • (rot n * (h.L * diagonal ![1+A,1-A] +
        diagonal ![1+A,1-A] * h.U) * rot n) := by
    rw [factor_coupled, mixL, mixU]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, key, key',
      smul_smul, Matrix.mul_add, Matrix.add_mul, smul_add]
    norm_num
  rw [h.equation, untwist_target] at eqn
  simpa only [map_add, map_one, map_mul] using congrArg flatten eqn


open scoped Matrix.Norms.L2Operator

/-- Lower spectral-norm bound for the extracted channel, before passing to the physical matrix. -/
theorem compression_growth [NeZero n] {A P Q : M n} (h : ChannelData A P Q) :
    (87/200 : ℝ) * ‖Q * P⁻¹‖ - 6/25 ≤ ‖h.L 1 0‖ := by
  have bound := norm_sub_le (h.L 1 0) ((6/25 : ℝ) • (1 : M n))
  rw [h.compression, add_sub_cancel_left] at bound
  rw [norm_smul, norm_smul, norm_one, mul_one] at bound
  norm_num at bound
  rw [h.compression]
  linarith

end MO387302.Gauge
