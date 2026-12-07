import W57CyclicSpacing

/-! A unit-separated planar configuration has at most six other sites within
distance 21/20 of any site. Radial projection moves each neighbor by at most
1/20, leaving projected pairs at distance at least 9/10 on the unit circle. -/

namespace W57.NearUnitDegree

private noncomputable def direction (z : ℂ) : ℂ :=
  Complex.exp ((z.arg : ℂ) * Complex.I)

private theorem norm_direction (z : ℂ) : ‖direction z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem radial_error (z : ℂ) (hz : 1 ≤ ‖z‖) :
    dist z (direction z) = ‖z‖ - 1 := by
  have hz' : (‖z‖ : ℂ) * direction z = z := Complex.norm_mul_exp_arg_mul_I z
  calc
    _ = ‖((‖z‖ - 1 : ℝ) : ℂ) * direction z‖ := by
      rw [dist_eq_norm, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, hz']
    _ = _ := by
      rw [norm_mul, norm_direction, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hz)]

/-- A unit-separated family in an annulus of radii 1 and 21/20 has at most
six members. The labels need only be finite on the specified set. -/
theorem annulus_card_le_six {ι : Type*} (S : Finset ι) (P : ι → ℂ) (c : ℂ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (P i) (P j))
    (hr : ∀ i ∈ S, 1 ≤ dist (P i) c ∧ dist (P i) c ≤ 21/20) : S.card ≤ 6 := by
  classical
  let v (i : ι) := P i - c
  let f (i : ι) := direction (v i)
  have he (i) (hi : i ∈ S) : dist (v i) (f i) ≤ 1/20 := by
    have h : 1 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 21/20 := by
      simpa only [v, dist_eq_norm] using hr i hi
    change dist (v i) (direction (v i)) ≤ _
    rw [radial_error _ h.1]
    linarith only [h.2]
  have hs (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : i ≠ j) :
      (9/10 : ℝ) ≤ dist (f i) (f j) := by
    have h : 1 ≤ dist (v i) (v j) := by
      simpa only [v, dist_sub_right] using hsep i hi j hj hne
    have ht := dist_triangle4 (v i) (f i) (f j) (v j)
    rw [dist_comm (f j) (v j)] at ht
    linarith only [h, ht, he i hi, he j hj]
  have hinj : Set.InjOn f (S : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    have h := hs i hi j hj hne
    rw [hij, dist_self] at h
    norm_num at h
  let Q := S.image f
  have hcard : Q.card = S.card := Finset.card_image_of_injOn hinj
  have hQ (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) (hne : x ≠ y) :
      (9/10 : ℝ) ≤ dist x y := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hs i hi j hj (fun e => hne (congrArg f e))
  by_contra! hm
  have hseven : 7 ≤ Q.card := by omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, _, hyz, hshort⟩ :=
    CyclicSpacing.exists_short_chords Q (D := 1) (by norm_num) (by omega) (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact norm_direction _)
  have hR : (7 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hseven
  have hpair := add_le_add (hQ x hx y hy hxy) (hQ y hy z hz hyz)
  have hlow := mul_le_mul hR hpair (by norm_num : (0:ℝ) ≤ 9/10 + 9/10)
    (by positivity : 0 ≤ (Q.card : ℝ))
  linarith only [hlow, hshort, Real.pi_lt_d4]

open scoped Classical in
/-- Every vertex of the graph joining unit-separated planar sites at distance
at most 21/20 has degree at most six. -/
theorem plane_neighbor_card_le_six {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (P : ι → EuclideanSpace ℝ (Fin 2)) {i : ι} (hi : i ∈ S)
    (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → 1 ≤ dist (P j) (P k)) :
    (S.filter fun j => j ≠ i ∧ dist (P j) (P i) ≤ 21/20).card ≤ 6 := by
  classical
  apply annulus_card_le_six _ (fun j => Complex.orthonormalBasisOneI.repr.symm (P j))
    (Complex.orthonormalBasisOneI.repr.symm (P i))
  · intro j hj k hk hjk
    rw [Complex.orthonormalBasisOneI.repr.symm.dist_map]
    exact hsep j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk
  · intro j hj
    obtain ⟨hj, hji, hd⟩ := Finset.mem_filter.mp hj
    rw [Complex.orthonormalBasisOneI.repr.symm.dist_map]
    exact ⟨hsep j hj i hi hji, hd⟩

end W57.NearUnitDegree

#print axioms W57.NearUnitDegree.annulus_card_le_six
#print axioms W57.NearUnitDegree.plane_neighbor_card_le_six
