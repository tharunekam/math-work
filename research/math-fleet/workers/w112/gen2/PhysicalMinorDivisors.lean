import AmbientUnitMinor

/-! A determinant expansion over the actual possible chamber selections.
Surjectivity forces every common divisor of the physical maximal minors to
divide one. This also gives a same-board unit whenever a single modulus
covers its nonunit minors. -/
namespace W112.PhysicalMinorDivisors

open OMA.S_mo_364725 W112.DualShape
open W112.FinitePhysicalSelection W112.PhysicalIncidenceMatrix W112.AmbientUnitMinor
open W112.DualPhysicalSurjectivity (fullDual)

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R]

/-- The sum is over ordered choices. A repeated physical column gives zero. -/
theorem det_product_expansion (A : Matrix R C ℤ) (B : Matrix C R ℤ) :
    (A*B).det = ∑ f : R → C, (∏ i, B (f i) i) * (A.submatrix id f).det := by
  classical
  let L := (Matrix.detRowAlternating : (R → ℤ) [⋀^R]→ₗ[ℤ] ℤ).toMultilinearMap
  let g (i : R) (c : C) : R → ℤ := B c i • (fun r => A r c)
  have product_rows : (A*B).transpose = (fun i => ∑ c, g i c) := by
    funext i j
    change (∑ c, A j c * B c i) = (∑ c, g i c) j
    simp only [Finset.sum_apply,g,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro c _
    exact mul_comm _ _
  calc
    (A*B).det = L (A*B).transpose := (Matrix.det_transpose _).symm
    _ = ∑ f : R → C, L (fun i => g i (f i)) := by
      rw [product_rows]
      exact L.map_sum g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      change L (fun i => B (f i) i • (fun r => A r (f i))) = _
      rw [L.map_smul_univ]
      change (∏ i, B (f i) i) * (A.submatrix id f).transpose.det = _
      rw [Matrix.det_transpose]

theorem common_divisor (A : Matrix R C ℤ) (surj : Function.Surjective A.mulVec)
    (d : ℤ) (common : ∀ k : R ↪ C, d ∣ (A.submatrix id k).det) : d ∣ 1 := by
  classical
  obtain ⟨B,inv⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
  have divides : d ∣ (A*B).det := by
    rw [det_product_expansion]
    apply Finset.dvd_sum
    intro f _
    by_cases inj : Function.Injective f
    · exact dvd_mul_of_dvd_right (common ⟨f,inj⟩) _
    · have collide : ∃ i j, f i = f j ∧ i ≠ j := by
        by_contra no
        apply inj
        intro i j he
        by_contra neq
        exact no ⟨i,j,he,neq⟩
      obtain ⟨i,j,he,neq⟩ := collide
      have zero : (A.submatrix id f).det = 0 := by
        apply Matrix.det_zero_of_column_eq neq
        intro r
        change A r (f i) = A r (f j)
        rw [he]
      rw [zero,mul_zero]
      exact dvd_zero _
  simpa only [inv,Matrix.det_one] using divides

theorem minor_avoiding_divisor (A : Matrix R C ℤ) (surj : Function.Surjective A.mulVec)
    (d : ℤ) (nonunit : ¬d ∣ 1) : ∃ k : R ↪ C, ¬d ∣ (A.submatrix id k).det := by
  classical
  by_contra no
  apply nonunit
  apply common_divisor A surj d
  intro k
  by_contra notdiv
  exact no ⟨k,notdiv⟩

/-- On any original, finding a common prime divisor of all its nonunit full
minors suffices. No determinant on a different face set enters the test. -/
theorem ambient_unit_of_exceptional_divisor {m n p : ℕ} {X : Family m}
    (dim : m = n+(p+1)+2) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X) (d : ℤ) (nonunit : ¬d ∣ 1)
    (bad : ∀ k : Ridge a p ↪ Chamber (fullDual X) p,
      ((matrix a (fullDual X) p).submatrix id k).det ≠ 1 →
      ((matrix a (fullDual X) p).submatrix id k).det ≠ -1 →
        d ∣ ((matrix a (fullDual X) p).submatrix id k).det) : HasAmbientUnit a X p := by
  classical
  obtain ⟨k,h⟩ := minor_avoiding_divisor _ (ambient_matrix_surjective dim a cx dx vx ax) d nonunit
  refine ⟨k,?_⟩
  by_contra no
  exact h (bad k (fun he => no (Or.inl he)) (fun he => no (Or.inr he)))

theorem board_extension_iff_ambient {m n p : ℕ} {X : Family m} (dim : m = n+(p+1)+2)
    (hn : 0 < n) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v} ∈ X) :
    (∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y) ↔ HasAmbientUnit a X p := by
  rw [W112.RegisteredPhysicalCriterion.extension_iff_projected_rows dim hn cx dx vx a,
    ←board_unit_iff dim dx a]
  constructor
  · rintro ⟨T,b⟩
    have h := (basis_iff_bijective a (registered T.val) p).mp b
    have onto : Function.Bijective (matrix a (registered T.val) p).mulVec := by
      have eq := funext (matrix_mulVec a (registered T.val) p)
      rwa [eq]
    obtain ⟨e,det⟩ := (W112.UnimodularPhysicalSelection.bijective_iff_unit_ordering _).mp onto
    exact ⟨T,e,det⟩
  · rintro ⟨T,e,det⟩
    have h := (W112.UnimodularPhysicalSelection.bijective_iff_unit_ordering
      (matrix a (registered T.val) p)).mpr ⟨e,det⟩
    rw [funext (matrix_mulVec a (registered T.val) p)] at h
    exact ⟨T,(basis_iff_bijective a (registered T.val) p).mpr h⟩

theorem every_prime_has_physical_basis {m n p : ℕ} {X : Family m}
    (dim : m = n+(p+1)+2) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X) (q : ℕ) (hq : Nat.Prime q) :
    ∃ k : Ridge a p ↪ Chamber (fullDual X) p,
      ¬ (q : ℤ) ∣ ((matrix a (fullDual X) p).submatrix id k).det := by
  apply minor_avoiding_divisor _ (ambient_matrix_surjective dim a cx dx vx ax)
  intro h
  have nd : q ∣ 1 := by exact_mod_cast h
  have le := Nat.le_of_dvd (by decide : 0 < 1) nd
  have ll := hq.two_le
  omega

/-- In particular, a uniform bound of two on the absolute values of the
full physical minors gives an integral registered extension, including all
of its prescribed original faces. -/
theorem extension_of_small_minors {m n p : ℕ} {X : Family m} (dim : m = n+(p+1)+2)
    (hn : 0 < n) (a : Fin m) (cx : IsComplex X) (dx : HasDim X n)
    (vx : ∀ v : Fin m, {v} ∈ X) (ax : Acyclic X)
    (bound : ∀ k : Ridge a p ↪ Chamber (fullDual X) p,
      -2 ≤ ((matrix a (fullDual X) p).submatrix id k).det ∧
        ((matrix a (fullDual X) p).submatrix id k).det ≤ 2) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s ∈ Y := by
  apply (board_extension_iff_ambient dim hn a cx dx vx).mpr
  apply ambient_unit_of_exceptional_divisor dim a cx dx vx ax 2 (by norm_num)
  intro k pos neg
  have h := bound k
  omega

end W112.PhysicalMinorDivisors
