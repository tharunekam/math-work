import Mathlib

/-! The spectral restriction for the defect-one quotient. The argument is the
integer multiplicity constraint in W103's nontriangular-edge analysis.
A rank-one shift supplies a single involution on the full vertex space. -/

namespace W68DefectOneQuotient

theorem degree_of_integer_multiplicity (k t : ℤ) (hk : 3 ≤ k)
    (mult : k^2 = t^2 * (k-2)) : k = 3 ∨ k = 6 := by
  have factor : (k-2) * (t^2-k-2) = 4 := by nlinarith only [mult]
  have pos : 1 ≤ t^2-k-2 := by
    by_contra! h
    have hz := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ k-2)
      (by omega : t^2-k-2 ≤ 0)
    omega
  have bound := mul_le_mul_of_nonneg_left pos (by omega : 0 ≤ k-2)
  have hk' : k ≤ 6 := by nlinarith only [bound, factor]
  interval_cases k
  · exact Or.inl rfl
  · exfalso
    norm_num at mult
    have low : -17 ≤ 6*t := by nlinarith only [mult, sq_nonneg (t+3)]
    have high : 6*t ≤ 17 := by nlinarith only [mult, sq_nonneg (t-3)]
    have lo : -2 ≤ t := by omega
    have hi : t ≤ 2 := by omega
    interval_cases t <;> norm_num at mult
  · norm_num at mult
    omega
  · exact Or.inr rfl

/-- Over the reals the trace of an involution is its dimension minus twice
the rank of the projector onto its negative eigenspace. -/
theorem involution_trace {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℝ) (invol : T*T = 1) :
    ∃ r : ℕ, T.trace = (Fintype.card V : ℝ) - 2*r := by
  let E : Matrix V V ℝ := (1/2 : ℝ) • (1-T)
  have sq : (1-T)*(1-T) = (2 : ℝ) • (1-T) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, invol, two_smul]
    abel
  have idem : E*E=E := by
    change ((1/2 : ℝ) • (1-T))*((1/2 : ℝ) • (1-T)) = (1/2 : ℝ) • (1-T)
    rw [smul_mul_assoc, mul_smul_comm, sq, smul_smul, smul_smul]
    norm_num
  let f := Matrix.toLinAlgEquiv' E
  have proj : IsIdempotentElem f := by
    change Matrix.toLinAlgEquiv' E * Matrix.toLinAlgEquiv' E = Matrix.toLinAlgEquiv' E
    rw [← map_mul, idem]
  refine ⟨Module.finrank ℝ (LinearMap.range f), ?_⟩
  have tr := proj.isProj_range.trace
  change LinearMap.trace ℝ (V → ℝ) (Matrix.toLin' E) =
    (Module.finrank ℝ (LinearMap.range f) : ℝ) at tr
  rw [Matrix.trace_toLin'_eq] at tr
  simp only [E, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, smul_eq_mul] at tr
  linarith only [tr]

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

/-- If every pair of distinct vertices of a nonempty simple regular graph
has exactly two common neighbors, its degree at least three is three or six. -/
theorem degree_three_or_six (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 3 ≤ k) (reg : ∀ i, G.degree i = k)
    (common : ∀ i j, i ≠ j → Fintype.card (G.commonNeighbors i j) = 2) :
    k = 3 ∨ k = 6 := by
  classical
  let A := G.adjMatrix ℝ
  let J : Matrix V V ℝ := fun _ _ => 1
  let m : ℝ := Fintype.card V
  let q : ℝ := k
  have hm : 0 < m := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hq : 3 ≤ q := by exact_mod_cast hk
  have AJ : A*J = q • J := by
    ext i j
    simp [A, J, q, reg]
  have JA : J*A = q • J := by
    ext i j
    simp [A, J, q, reg]
  have JJ : J*J = m • J := by
    ext i j
    simp [J, m, Matrix.mul_apply]
  have AA : A*A = (q-2) • (1 : Matrix V V ℝ) + (2 : ℝ) • J := by
    ext i j
    by_cases h : i=j
    · subst j
      change (G.adjMatrix ℝ * G.adjMatrix ℝ) i i = _
      rw [SimpleGraph.adjMatrix_mul_self_apply_self, reg]
      simp [J, q]
    · have entry : (G.adjMatrix ℝ * G.adjMatrix ℝ) i j =
          (Fintype.card (G.commonNeighbors i j) : ℝ) := by
        simp only [SimpleGraph.adjMatrix_mul_apply, SimpleGraph.adjMatrix_apply]
        rw [← Set.toFinset_card]
        have sets : (G.commonNeighbors i j).toFinset =
            (G.neighborFinset i).filter (fun u => G.Adj u j) := by
          ext u
          simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.adj_comm]
        rw [sets]
        simp
      change (G.adjMatrix ℝ * G.adjMatrix ℝ) i j = _
      rw [entry, common i j h]
      simp [J, Matrix.one_apply, h]
  let v : V := Classical.arbitrary V
  have eqmat := mul_assoc A A J
  rw [AA, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, JJ, AJ,
    mul_smul_comm, AJ, smul_smul, smul_smul] at eqmat
  have parameter := congrArg (fun B : Matrix V V ℝ => B v v) eqmat
  change (q-2)*1 + (2*m)*1 = (q*q)*1 at parameter
  let d := Real.sqrt (q-2)
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have dd : d^2 = q-2 := Real.sq_sqrt (by linarith)
  let c := (d-q)/m
  have coeff : 2 + c*q + c*q + c*c*m = 0 := by
    have numerator : 2*m + 2*(d-q)*q + (d-q)^2 = 0 := by nlinarith only [dd, parameter]
    calc
      2 + c*q + c*q + c*c*m = (2*m + 2*(d-q)*q + (d-q)^2)/m := by
        dsimp [c]
        field_simp [hm.ne'] <;> ring
      _ = 0 := by rw [numerator, zero_div]
  let S := A + c • J
  have SS : S*S = (d*d) • (1 : Matrix V V ℝ) := by
    dsimp only [S]
    rw [add_mul, mul_add, mul_add, AA, mul_smul_comm, AJ, smul_mul_assoc, JA,
      smul_mul_assoc, mul_smul_comm, JJ]
    simp only [smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J]
    rw [← dd]
    linear_combination coeff
  let T := d⁻¹ • S
  have TT : T*T=1 := by
    dsimp only [T]
    rw [smul_mul_assoc, mul_smul_comm, SS, smul_smul, smul_smul]
    have scal : (d⁻¹ * d⁻¹) * (d*d) = 1 := by field_simp [hd.ne']
    first | rw [scal, one_smul] | rw [← mul_assoc, scal, one_smul]
  obtain ⟨r, tr⟩ := involution_trace T TT
  have traceJ : J.trace = m := by simp [J, m, Matrix.trace, Matrix.diag_apply]
  have traceA : A.trace = 0 := G.trace_adjMatrix ℝ
  have tformula : d⁻¹ * (c*m) = m - 2*(r:ℝ) := by
    simpa only [T, S, Matrix.trace_smul, Matrix.trace_add, traceA, traceJ,
      zero_add, smul_eq_mul] using tr
  have cm : c*m = d-q := by dsimp [c]; field_simp [hm.ne']
  rw [cm] at tformula
  have kdiv : q = (1-m+2*(r:ℝ))*d := by
    field_simp [hd.ne'] at tformula
    nlinarith only [tformula]
  let t : ℤ := 1 - (Fintype.card V : ℤ) + 2*(r:ℤ)
  have trcast : (t:ℝ) = 1-m+2*(r:ℝ) := by simp [t,m]
  have sqk : q^2 = (t:ℝ)^2 * (q-2) := by
    calc
      q^2 = ((t:ℝ)*d)^2 := by rw [trcast, ← kdiv]
      _ = (t:ℝ)^2 * (q-2) := by rw [mul_pow, dd]
  change (k:ℝ)^2 = (t:ℝ)^2 * ((k:ℝ)-2) at sqk
  have iz : (k:ℤ)^2 = t^2 * ((k:ℤ)-2) := by exact_mod_cast sqk
  rcases degree_of_integer_multiplicity (k:ℤ) t (by exact_mod_cast hk) iz with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

end W68DefectOneQuotient
