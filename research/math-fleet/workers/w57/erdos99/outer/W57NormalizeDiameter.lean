import W57UnitComponentLists

open scoped Classical

namespace W57.ActiveConnectivity

private theorem unit_mul_dist {u : ℂ} (hu : ‖u‖ = 1) (x y : ℂ) :
    dist (u*x) (u*y) = dist x y := by
  rw [dist_eq_norm,← mul_sub,norm_mul,hu,one_mul,← dist_eq_norm]

private theorem unit_mul_pairs {ι : Type*} [Fintype ι] (P : ι → ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    pairsAt (fun i => u*P i) 1 = pairsAt P 1 := by
  classical
  ext e
  simp only [pairsAt,Finset.mem_filter,Finset.mem_univ,true_and,unit_mul_dist hu]

/-- Complex rotations preserve maximality relative to oriented edge vectors.
A candidate for the rotated placement is compared after applying the inverse rotation. -/
theorem TriangleFreeMaximal.mul_unit {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) {u : ℂ} (hu : ‖u‖ = 1) :
    TriangleFreeMaximal (fun i => u*P i) D := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hi : ‖u⁻¹‖ = 1 := by rw [norm_inv,hu,inv_one]
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    simpa only [unit_mul_dist hu] using hM.1 i j hij
  · intro i j k h₁ h₂ h₃
    exact hM.2.1 i j k ((unit_mul_dist hu _ _) ▸ h₁) ((unit_mul_dist hu _ _) ▸ h₂)
      ((unit_mul_dist hu _ _) ▸ h₃)
  · intro Q hf ht hv
    let R (i : ι) := u⁻¹*Q i
    have hF : Feasible R D := by
      intro i j hij
      simpa only [R,unit_mul_dist hi] using hf i j hij
    have hT : NoUnitTriangle R := by
      intro i j k h₁ h₂ h₃
      exact ht i j k ((unit_mul_dist hi _ _) ▸ h₁) ((unit_mul_dist hi _ _) ▸ h₂)
        ((unit_mul_dist hi _ _) ▸ h₃)
    have hV : KeepsUnitVectors P R := by
      intro i j hij
      have he := hv i j ((unit_mul_dist hu _ _).trans hij)
      have he' := congrArg (fun z : ℂ => u⁻¹*z) he
      simpa only [R,mul_sub,← mul_assoc,inv_mul_cancel₀ hn,one_mul] using he'
    have hcount := hM.2.2 R hF hT hV
    rw [unit_mul_pairs P hu]
    simpa only [R,unit_mul_pairs Q hi] using hcount

/-- Rotate and translate an arbitrary directed diameter to the real interval [0,D].
All pairwise distances, unit reachability and relative triangle-free maximality survive. -/
theorem normalize_diameter {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) {a d : ι} (hdiam : dist (P a) (P d) = D) (hD : 0 < D) :
    ∃ Q : ι → ℂ, TriangleFreeMaximal Q D ∧ Q a=0 ∧ Q d=(D:ℂ) ∧
      (∀ i j, dist (Q i) (Q j) = dist (P i) (P j)) ∧
      ∀ i j, UnitReach Q i j ↔ UnitReach P i j := by
  let z := P d-P a
  have hz : ‖z‖ = D := by
    change ‖P d-P a‖=D
    rw [← dist_eq_norm,dist_comm,hdiam]
  have hn : z ≠ 0 := by intro h; rw [h,norm_zero] at hz; linarith
  let u : ℂ := (D:ℂ)/z
  have hu : ‖u‖=1 := by
    dsimp only [u]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,hz,div_self hD.ne']
  let Q (i : ι) := u*(P i-P a)
  have hQ : TriangleFreeMaximal Q D := by
    simpa only [Q,sub_eq_add_neg] using (hM.add_right (-P a)).mul_unit hu
  have hd (i j : ι) : dist (Q i) (Q j) = dist (P i) (P j) := by
    simp only [Q,unit_mul_dist hu,sub_eq_add_neg,dist_add_right]
  refine ⟨Q,hQ,by simp [Q],?_,hd,?_⟩
  · change ((D:ℂ)/z)*z=(D:ℂ)
    exact div_mul_cancel₀ _ hn
  · intro i j
    constructor <;> intro hr
    · exact Relation.ReflTransGen.lift id (fun i j h => (hd i j).symm.trans h) _ _ hr
    · exact Relation.ReflTransGen.lift id (fun i j h => (hd i j).trans h) _ _ hr

/-- Transport a horizontal-diameter connectivity theorem to arbitrary planar orientation. -/
theorem connected_from_normalized {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) {a d : ι} (hr : UnitReach P a d)
    (hdiam : dist (P a) (P d) = D) (hD : 0 < D)
    (hnormal : ∀ Q : ι → ℂ, TriangleFreeMaximal Q D → Q a=0 → Q d=(D:ℂ) →
      UnitReach Q a d → ∀ i j, UnitReach Q i j) :
    ∀ i j, UnitReach P i j := by
  obtain ⟨Q,hQ,ha,hd,_,hp⟩ := normalize_diameter hM hdiam hD
  intro i j
  exact (hp i j).mp (hnormal Q hQ ha hd ((hp a d).mpr hr) i j)

#print axioms normalize_diameter
#print axioms connected_from_normalized

end W57.ActiveConnectivity
