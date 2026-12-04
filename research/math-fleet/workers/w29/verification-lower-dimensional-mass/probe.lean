import OMAStatements.S_mo_361229

namespace ProfiniteDomain.ClosedPointDegree

/-- The residue extension degree of an actual closed point over the given field. -/
noncomputable def degree (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (m : MaximalSpectrum A) : ℕ :=
  Module.finrank k (A ⧸ m.1)

theorem degree_pos (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (m : MaximalSpectrum A) : 0 < degree k A m := by
  letI := Ideal.Quotient.field m.1
  letI : Module.Finite k (A ⧸ m.1) := finite_of_finite_type_of_isJacobsonRing k _
  exact Module.finrank_pos

theorem residue_card_eq (k A : Type*) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : MaximalSpectrum A) :
    Nat.card (A ⧸ m.1) = Nat.card k ^ degree k A m := by
  letI := Ideal.Quotient.field m.1
  letI : Module.Finite k (A ⧸ m.1) := finite_of_finite_type_of_isJacobsonRing k _
  letI : Finite (A ⧸ m.1) := Module.finite_of_finite k
  exact Module.natCard_eq_pow_finrank

/-- Finite type gives a finite set of maps into every finite coefficient algebra. -/
theorem finite_algHom (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K] :
    Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let restriction : (A →ₐ[k] K) → (Fin n → K) :=
    fun f i => f (g (MvPolynomial.X i))
  apply Finite.of_injective restriction
  intro f h he
  have hc : f.comp g = h.comp g := MvPolynomial.algHom_ext fun i =>
    congrFun he i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hg a
  exact DFunLike.congr_fun hc p

/-- Closed points of a fixed residue degree inject into points over an extension
of that degree. No choice of embeddings changes the recovered closed kernel. -/
theorem card_degree_le_points (k A K : Type*) [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K]
    (n : ℕ) (hK : Module.finrank k K = n) :
    Finite {m : MaximalSpectrum A // degree k A m = n} ∧
      Nat.card {m : MaximalSpectrum A // degree k A m = n} ≤ Nat.card (A →ₐ[k] K) := by
  classical
  letI : Finite (A →ₐ[k] K) := finite_algHom k A K
  let point := {m : MaximalSpectrum A // degree k A m = n}
  have chooseHom (m : point) : Nonempty ((A ⧸ m.1.1) →ₐ[k] K) := by
    letI := Ideal.Quotient.field m.1.1
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    change degree k A m.1 ∣ Module.finrank k K
    rw [m.2, hK]
  let f (m : point) : A →ₐ[k] K :=
    (Classical.choice (chooseHom m)).comp (Ideal.Quotient.mkₐ k m.1.1)
  have hker (m : point) : RingHom.ker (f m).toRingHom = m.1.1 := by
    letI := Ideal.Quotient.field m.1.1
    exact (RingHom.ker_comp_of_injective _
      (Classical.choice (chooseHom m)).injective).trans Ideal.mk_ker
  have hi : Function.Injective f := by
    intro m l he
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact (hker m).symm.trans
      ((congrArg (fun h : A →ₐ[k] K => RingHom.ker h.toRingHom) he).trans (hker l))
  exact ⟨Finite.of_injective f hi, Nat.card_le_card_of_injective f hi⟩

/-- A point over the coefficient field is surjective. -/
theorem base_point_surjective (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (f : A →ₐ[k] k) : Function.Surjective f :=
  fun x => ⟨algebraMap k A x, f.commutes x⟩

/-- Kernels distinguish maps into the coefficient field itself. -/
theorem base_point_kernel_injective (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    Function.Injective (fun f : A →ₐ[k] k => RingHom.ker f.toRingHom) := by
  intro f g he
  change RingHom.ker f.toRingHom = RingHom.ker g.toRingHom at he
  apply AlgHom.ext
  intro a
  have hm : a - algebraMap k A (f a) ∈ RingHom.ker f.toRingHom := by
    change f (a - algebraMap k A (f a)) = 0
    simp only [map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [he] at hm
  change g (a - algebraMap k A (f a)) = 0 at hm
  simp only [map_sub, g.commutes, Algebra.algebraMap_self_apply] at hm
  exact (sub_eq_zero.mp hm).symm

/-- Degree-one closed points are exactly rational points, with multiplicity one. -/
noncomputable def degreeOneEquiv (k A : Type*) [Field k] [Finite k] [CommRing A]
    [Algebra k A] :
    (A →ₐ[k] k) ≃ {m : MaximalSpectrum A // degree k A m = 1} := by
  classical
  let kernelPoint (f : A →ₐ[k] k) : MaximalSpectrum A :=
    ⟨RingHom.ker f.toRingHom,
      RingHom.ker_isMaximal_of_surjective f.toRingHom (base_point_surjective k A f)⟩
  have hk (f : A →ₐ[k] k) : degree k A (kernelPoint f) = 1 := by
    change Module.finrank k (A ⧸ RingHom.ker f.toRingHom) = 1
    let e : (A ⧸ RingHom.ker f.toRingHom) ≃ₐ[k] k :=
      Ideal.quotientKerAlgEquivOfSurjective (base_point_surjective k A f)
    simpa only [Module.finrank_self] using e.toLinearEquiv.finrank_eq
  let toPoint (f : A →ₐ[k] k) := (⟨kernelPoint f, hk f⟩ :
    {m : MaximalSpectrum A // degree k A m = 1})
  apply Equiv.ofBijective toPoint
  constructor
  · intro f g he
    apply base_point_kernel_injective k A
    exact congrArg (fun m : {m : MaximalSpectrum A // degree k A m = 1} => m.1.1) he
  · intro m
    letI := Ideal.Quotient.field m.1.1
    have hh : Nonempty ((A ⧸ m.1.1) →ₐ[k] k) := by
      apply FiniteField.nonempty_algHom_of_finrank_dvd
      change degree k A m.1 ∣ Module.finrank k k
      rw [m.2, Module.finrank_self]
    let g := Classical.choice hh
    let f := g.comp (Ideal.Quotient.mkₐ k m.1.1)
    refine ⟨f, ?_⟩
    apply Subtype.ext
    apply MaximalSpectrum.ext
    exact (RingHom.ker_comp_of_injective _ g.injective).trans Ideal.mk_ker

theorem card_degree_one (k A : Type*) [Field k] [Finite k] [CommRing A] [Algebra k A] :
    Nat.card {m : MaximalSpectrum A // degree k A m = 1} = Nat.card (A →ₐ[k] k) :=
  Nat.card_congr (degreeOneEquiv k A).symm

end ProfiniteDomain.ClosedPointDegree

namespace ProfiniteDomain.FiniteExtensions

/-- Every positive degree occurs over the actual given finite coefficient field.
The algebra structure is constructed, rather than replacing the coefficient field
by an abstract field of the same cardinality. -/
theorem exists_extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_field : Field K) (_algebra : Algebra k K),
      Finite K ∧ Module.finrank k K = n ∧ Nat.card K = Nat.card k ^ n := by
  classical
  letI := Fintype.ofFinite k
  obtain ⟨p, hchar, _r, hp, _hc⟩ := FiniteField.card' k
  letI : CharP k p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let r := Module.finrank (ZMod p) k
  have hr : 0 < r := Module.finrank_pos
  let K := GaloisField p (r * n)
  have hK : Module.finrank (ZMod p) K = r * n :=
    GaloisField.finrank p (mul_ne_zero (Nat.ne_of_gt hr) (Nat.ne_of_gt hn))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := k) (L := K) (by rw [hK]; exact dvd_mul_right r n)
  letI : Algebra k K := f.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hdegree : Module.finrank k K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) k K
    rw [hK] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdegree, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k), hdegree]

end ProfiniteDomain.FiniteExtensions

namespace ProfiniteDomain.ClosedPointCounts

open ProfiniteDomain.ClosedPointDegree

theorem finite_degree_stratum (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (n : ℕ) :
    Finite {m : MaximalSpectrum A // degree k A m = n} := by
  classical
  by_cases hn : n = 0
  · subst n
    haveI : IsEmpty {m : MaximalSpectrum A // degree k A m = 0} :=
      ⟨fun m => (Nat.ne_of_gt (degree_pos k A m.1)) m.2⟩
    infer_instance
  · obtain ⟨K, hField, hAlg, hFinite, hdegree, _hcard⟩ :=
      FiniteExtensions.exists_extension k n (Nat.pos_of_ne_zero hn)
    letI : Field K := hField
    letI : Algebra k K := hAlg
    letI : Finite K := hFinite
    exact (card_degree_le_points k A K n hdegree).1

theorem card_degree_zero (k A : Type) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] :
    Nat.card {m : MaximalSpectrum A // degree k A m = 0} = 0 := by
  classical
  haveI : IsEmpty {m : MaximalSpectrum A // degree k A m = 0} :=
    ⟨fun m => (Nat.ne_of_gt (degree_pos k A m.1)) m.2⟩
  letI := Fintype.ofFinite {m : MaximalSpectrum A // degree k A m = 0}
  simp [Nat.card_eq_fintype_card]

/-- A uniform point bound over all finite extensions bounds every actual
closed-point degree stratum, with the same exponent and constant. -/
theorem degree_count_upper (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) (n : ℕ) :
    Nat.card {m : MaximalSpectrum A // degree k A m = n} ≤ M * Nat.card k ^ (n * d) := by
  by_cases hn : n = 0
  · subst n
    rw [card_degree_zero k A]
    exact Nat.zero_le _
  · obtain ⟨K, hField, hAlg, hFinite, hdegree, hcard⟩ :=
      FiniteExtensions.exists_extension k n (Nat.pos_of_ne_zero hn)
    letI : Field K := hField
    letI : Algebra k K := hAlg
    letI : Finite K := hFinite
    calc
      _ ≤ Nat.card (A →ₐ[k] K) := (card_degree_le_points k A K n hdegree).2
      _ ≤ M * Nat.card K ^ d := pointBound K
      _ = _ := by rw [hcard, pow_mul]

/-- The leading-dimensional normalization of the actual closed-point degree count. -/
noncomputable def coefficient (k A : Type) [Field k] [CommRing A] [Algebra k A]
    (d n : ℕ) : ℝ :=
  (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) /
    ((Nat.card k : ℝ) ^ d) ^ n

theorem coefficient_zero (k A : Type) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) : coefficient k A d 0 = 0 := by
  simp only [coefficient, card_degree_zero k A, Nat.cast_zero, zero_div]

theorem coefficient_one (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] (d : ℕ) :
    coefficient k A d 1 = (Nat.card (A →ₐ[k] k) : ℝ) / (Nat.card k : ℝ) ^ d := by
  simp only [coefficient, card_degree_one k A, pow_one]

theorem coefficient_bounds (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) (n : ℕ) :
    0 ≤ coefficient k A d n ∧ coefficient k A d n ≤ (M : ℝ) := by
  have hq : 0 < (Nat.card k : ℝ) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card k)
  have hd : 0 < ((Nat.card k : ℝ) ^ d) ^ n := pow_pos (pow_pos hq d) n
  refine ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_iff₀ hd).2 ?_⟩
  have h : (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) ≤
      (M : ℝ) * (Nat.card k : ℝ) ^ (n * d) := by
    exact_mod_cast degree_count_upper k A d M pointBound n
  have hp : (Nat.card k : ℝ) ^ (n * d) = ((Nat.card k : ℝ) ^ d) ^ n := by
    rw [Nat.mul_comm n d, pow_mul]
  rwa [hp] at h

/-- An actual closed-point norm weight is exactly the geometric weight at its
positive residue extension degree. -/
theorem residue_weight_eq (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (s : ℝ) (m : MaximalSpectrum A) :
    (Nat.card (A ⧸ m.1) : ℝ) ^ s =
      ((Nat.card k : ℝ) ^ s) ^ degree k A m := by
  rw [residue_card_eq k A m, Nat.cast_pow]
  exact (Real.rpow_pow_comm (Nat.cast_nonneg _) s (degree k A m)).symm

/-- Normalizing the count cancels precisely the leading-dimensional part of the
actual residue-norm exponent. -/
theorem coefficient_weight (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] (d n : ℕ) (t : ℝ) :
    (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) *
        ((Nat.card k : ℝ) ^ (-((d : ℝ) + 1 + t))) ^ n =
      coefficient k A d n * ((Nat.card k : ℝ) ^ (-(1 + t))) ^ n := by
  let q := (Nat.card k : ℝ)
  have hq : 0 < q := by
    change 0 < (Nat.card k : ℝ)
    exact_mod_cast (Nat.card_pos : 0 < Nat.card k)
  have hscale : q ^ d * q ^ (-((d : ℝ) + 1 + t)) = q ^ (-(1 + t)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hq]
    congr 1
    ring
  have hden : (q ^ d) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero d hq.ne')
  change _ * (q ^ (-((d : ℝ) + 1 + t))) ^ n =
    _ / (q ^ d) ^ n * (q ^ (-(1 + t))) ^ n
  rw [← hscale, mul_pow, ← mul_assoc, div_mul_cancel₀ _ hden]

end ProfiniteDomain.ClosedPointCounts

namespace ProfiniteDomain.DegreeMass

/-- Summation by a discrete degree is legitimate once the finite strata have a
summable nonnegative total. This records convergence before reindexing. -/
theorem sum_by_degree {ι : Type*} (degree : ι → ℕ)
    (finiteStratum : ∀ n, Finite {i : ι // degree i = n})
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (Nat.card {i : ι // degree i = n} : ℝ) * w n)) :
    Summable (fun i : ι => w (degree i)) ∧
      (∑' i : ι, w (degree i)) =
        ∑' n : ℕ, (Nat.card {i : ι // degree i = n} : ℝ) * w n := by
  classical
  letI (n : ℕ) : Finite {i : ι // degree i = n} := finiteStratum n
  have stratum (n : ℕ) :
      (∑' i : {i : ι // degree i = n}, w (degree i.1)) =
        (Nat.card {i : ι // degree i = n} : ℝ) * w n := by
    letI := Fintype.ofFinite {i : ι // degree i = n}
    simp only [show (fun i : {i : ι // degree i = n} => w (degree i.1)) =
      (fun _ => w n) from funext fun i => congrArg w i.2]
    simp [tsum_fintype, Nat.card_eq_fintype_card]
  have summable : Summable (fun i : ι => w (degree i)) := by
    apply (summable_partition (fun i => hw (degree i))
      (s := fun n => {i : ι | degree i = n}) ?_).2
    · refine ⟨?_, ?_⟩
      · intro n
        change Summable (fun i : {i : ι // degree i = n} => w (degree i.1))
        letI : Finite {i : ι // degree i = n} := finiteStratum n
        exact Summable.of_finite
      · change Summable (fun n : ℕ => ∑' i : {i : ι // degree i = n}, w (degree i.1))
        simpa only [stratum] using hs
    · intro i
      exact ⟨degree i, rfl, fun n hn => hn.symm⟩
  refine ⟨summable, ?_⟩
  calc
    _ = ∑' n : ℕ, ∑' i : {i : ι // degree i = n}, w (degree i.1) :=
      (summable.hasSum.tsum_fiberwise degree).tsum_eq.symm
    _ = _ := tsum_congr stratum

/-- Positive degrees split the actual point sum into degree one and the complete
higher-degree tail, without leaving a degree-zero term. -/
theorem split_degree_one {ι : Type*} (degree : ι → ℕ)
    (finiteStratum : ∀ n, Finite {i : ι // degree i = n})
    (positive : ∀ i, 0 < degree i)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (Nat.card {i : ι // degree i = n} : ℝ) * w n)) :
    (∑' i : ι, w (degree i)) =
      (Nat.card {i : ι // degree i = 1} : ℝ) * w 1 +
        ∑' n : ℕ, (Nat.card {i : ι // degree i = n + 2} : ℝ) * w (n + 2) := by
  classical
  haveI : IsEmpty {i : ι // degree i = 0} :=
    ⟨fun i => (Nat.ne_of_gt (positive i.1)) i.2⟩
  letI := Fintype.ofFinite {i : ι // degree i = 0}
  have hzero : Nat.card {i : ι // degree i = 0} = 0 := by
    simp [Nat.card_eq_fintype_card]
  rw [(sum_by_degree degree finiteStratum w hw hs).2]
  have h := hs.sum_add_tsum_nat_add 2
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, hzero, Nat.cast_zero, zero_mul] using h.symm

/-- A bounded sequence multiplying a geometric tail admits a uniform quadratic
bound when the ratio is at most one half. -/
theorem bounded_geometric_tail (x M : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hM : 0 ≤ M) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) :
    Summable (fun n : ℕ => a n * x ^ (n + 2)) ∧
      0 ≤ (∑' n : ℕ, a n * x ^ (n + 2)) ∧
      (∑' n : ℕ, a n * x ^ (n + 2)) ≤ 2 * M * x ^ 2 := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hgeom : Summable (fun n : ℕ => x ^ (n + 2)) := by
    simpa only [pow_add] using (summable_geometric_of_norm_lt_one hnorm).mul_right (x ^ 2)
  have h0 (n : ℕ) : 0 ≤ a n * x ^ (n + 2) :=
    mul_nonneg (ha n).1 (pow_nonneg hx _)
  have hle (n : ℕ) : a n * x ^ (n + 2) ≤ M * x ^ (n + 2) :=
    mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx _)
  have hs := Summable.of_nonneg_of_le h0 hle (hgeom.mul_left M)
  have hinv : (1 - x)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
  have htail : (∑' n : ℕ, x ^ (n + 2)) ≤ 2 * x ^ 2 := by
    calc
      _ = (1 - x)⁻¹ * x ^ 2 := by
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv (sq_nonneg x)
  refine ⟨hs, tsum_nonneg h0, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, M * x ^ (n + 2) :=
      hs.tsum_le_tsum hle (hgeom.mul_left M)
    _ = M * ∑' n : ℕ, x ^ (n + 2) := tsum_mul_left
    _ ≤ M * (2 * x ^ 2) := mul_le_mul_of_nonneg_left htail hM
    _ = _ := by ring


/-- Normalized point-count coefficients with a square-root first-degree error
give a summable arithmetic fiber and the exact prime-norm error majorant. -/
theorem normalized_coefficients_error (q t C M : ℝ) (hq : 2 ≤ q) (ht : 0 < t)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) (ha0 : a 0 = 0)
    (ha1 : |a 1 - 1| ≤ C * q ^ (-(1 / 2 : ℝ))) :
    Summable (fun n : ℕ => a n * (q ^ (-(1 + t))) ^ n) ∧
      |(∑' n : ℕ, a n * (q ^ (-(1 + t))) ^ n) - q ^ (-(1 + t))| ≤
        C * q ^ (-(3 / 2 : ℝ)) + 2 * M * q ^ (-2 : ℝ) := by
  let x := q ^ (-(1 + t))
  have hqpos : 0 < q := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hqpos.le _
  have hxinv : x ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxhalf : x ≤ 1 / 2 := by
    calc
      _ ≤ q ^ (-1 : ℝ) := hxinv
      _ = q⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hqpos).2 (by nlinarith)
  have hx2 : x ^ 2 ≤ q ^ (-2 : ℝ) := by
    change (q ^ (-(1 + t))) ^ 2 ≤ q ^ (-2 : ℝ)
    rw [← Real.rpow_mul_natCast hqpos.le (-(1 + t)) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hs : Summable (fun n : ℕ => a n * x ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n))
      (fun n => mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx n))
      ((summable_geometric_of_norm_lt_one hnorm).mul_left M)
  obtain ⟨htail, htail0, htailBound⟩ :=
    bounded_geometric_tail x M hx hxhalf hM (fun n => a (n + 2)) (fun n => ha (n + 2))
  have hsum :
      (∑' n : ℕ, a n * x ^ n) =
        a 1 * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2) := by
    have h := hs.sum_add_tsum_nat_add 2
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, ha0, zero_mul, pow_one] using h.symm
  have hfirst : |a 1 - 1| * x ≤ C * q ^ (-(3 / 2 : ℝ)) := by
    calc
      _ ≤ (C * q ^ (-(1 / 2 : ℝ))) * x :=
        mul_le_mul_of_nonneg_right ha1 hx
      _ ≤ (C * q ^ (-(1 / 2 : ℝ))) * q ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hxinv
          (mul_nonneg hC (Real.rpow_nonneg hqpos.le _))
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hqpos]
        norm_num
  have htailBound' :
      (∑' n : ℕ, a (n + 2) * x ^ (n + 2)) ≤ 2 * M * q ^ (-2 : ℝ) :=
    htailBound.trans (mul_le_mul_of_nonneg_left hx2 (mul_nonneg (by norm_num) hM))
  refine ⟨hs, ?_⟩
  change |(∑' n : ℕ, a n * x ^ n) - x| ≤ _
  rw [hsum]
  calc
    _ = |(a 1 - 1) * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2)| := by
      congr 1
      ring
    _ ≤ |(a 1 - 1) * x| + |∑' n : ℕ, a (n + 2) * x ^ (n + 2)| :=
      abs_add_le _ _
    _ = |a 1 - 1| * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2) := by
      rw [abs_mul, abs_of_nonneg hx, abs_of_nonneg htail0]
    _ ≤ _ := add_le_add hfirst htailBound'

end ProfiniteDomain.DegreeMass

namespace ProfiniteDomain.LowerDimensionalMass

open ProfiniteDomain.ClosedPointDegree ProfiniteDomain.ClosedPointCounts

theorem positive_geometric_bound (x M : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hM : 0 ≤ M) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) (ha0 : a 0 = 0) :
    Summable (fun n : ℕ => a n * x ^ n) ∧
      0 ≤ (∑' n : ℕ, a n * x ^ n) ∧
      (∑' n : ℕ, a n * x ^ n) ≤ 2 * M * x := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hs : Summable (fun n : ℕ => a n * x ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n))
      (fun n => mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx n))
      ((summable_geometric_of_norm_lt_one hnorm).mul_left M)
  have hgeom : Summable (fun n : ℕ => M * x ^ (n + 1)) := by
    simpa only [pow_succ] using
      ((summable_geometric_of_norm_lt_one hnorm).mul_right x).mul_left M
  have hinv : (1 - x)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
  refine ⟨hs, tsum_nonneg (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n)), ?_⟩
  calc
    _ = ∑' n : ℕ, a (n + 1) * x ^ (n + 1) := by
      have h := hs.sum_add_tsum_nat_add 1
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, ha0, zero_mul] using h.symm
    _ ≤ ∑' n : ℕ, M * x ^ (n + 1) :=
      ((summable_nat_add_iff 1).2 hs).tsum_le_tsum
        (fun n => mul_le_mul_of_nonneg_right (ha (n + 1)).2 (pow_nonneg hx _)) hgeom
    _ = M * ((1 - x)⁻¹ * x) := by
      simp_rw [pow_succ]
      rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm]
    _ ≤ M * (2 * x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hx) hM
    _ = _ := by ring

/-- One extra norm power makes a finite-field fiber uniformly bounded by a
square-norm majorant. This estimate needs only a point upper bound. -/
theorem actual_fiber_mass_bound (k A : Type) [Field k] [Finite k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (d M : ℕ) (t : ℝ) (ht : 0 < t)
    (pointBound : ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ M * Nat.card K ^ d) :
    Summable (fun m : MaximalSpectrum A =>
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ∧
    0 ≤ (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ∧
    (∑' m : MaximalSpectrum A,
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) ≤
        2 * (M : ℝ) * (Nat.card k : ℝ) ^ (-2 : ℝ) := by
  classical
  let q := (Nat.card k : ℝ)
  let a : ℕ → ℝ := coefficient k A d
  let x := q ^ (-(1 + (1 + t)))
  let y := q ^ (-((d : ℝ) + 1 + (1 + t)))
  have hq : (2 : ℝ) ≤ q := by
    letI := Fintype.ofFinite k
    have hn : 2 ≤ Nat.card k := by
      simpa only [Nat.card_eq_fintype_card] using
        (Nat.succ_le_of_lt (Fintype.one_lt_card (α := k)))
    change (2 : ℝ) ≤ (Nat.card k : ℝ)
    exact_mod_cast hn
  have hqpos : 0 < q := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hqpos.le _
  have hxinv : x ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxhalf : x ≤ 1 / 2 := by
    calc
      _ ≤ q ^ (-1 : ℝ) := hxinv
      _ = q⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hqpos).2 (by nlinarith)
  have hx2 : x ≤ q ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨hs, hs0, hsbound⟩ := positive_geometric_bound x (M : ℝ) hx hxhalf
    (Nat.cast_nonneg M) a (coefficient_bounds k A d M pointBound) (coefficient_zero k A d)
  have heq (n : ℕ) :
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n =
        a n * x ^ n :=
    coefficient_weight k A d n (1 + t)
  have hseq : Summable (fun n : ℕ =>
      (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n) :=
    hs.congr fun n => (heq n).symm
  have hy : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨hpoints, hsum⟩ := DegreeMass.sum_by_degree (degree k A)
    (finite_degree_stratum k A) (fun n => y ^ n) (fun n => pow_nonneg hy n) hseq
  have hw (m : MaximalSpectrum A) :
      (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t))) =
        y ^ degree k A m :=
    residue_weight_eq k A (-((d : ℝ) + 1 + (1 + t))) m
  have hsum' :
      (∑' m : MaximalSpectrum A,
        (Nat.card (A ⧸ m.1) : ℝ) ^ (-((d : ℝ) + 1 + (1 + t)))) =
        ∑' n : ℕ, a n * x ^ n := by
    calc
      _ = ∑' m : MaximalSpectrum A, y ^ degree k A m := tsum_congr hw
      _ = ∑' n : ℕ,
          (Nat.card {m : MaximalSpectrum A // degree k A m = n} : ℝ) * y ^ n := hsum
      _ = _ := tsum_congr heq
  refine ⟨hpoints.congr (fun m => (hw m).symm), ?_, ?_⟩
  · rw [hsum']
    exact hs0
  · rw [hsum']
    exact hsbound.trans
      (mul_le_mul_of_nonneg_left hx2 (mul_nonneg (by norm_num) (Nat.cast_nonneg M)))

end ProfiniteDomain.LowerDimensionalMass

#print axioms ProfiniteDomain.ClosedPointCounts.degree_count_upper
#print axioms ProfiniteDomain.ClosedPointCounts.coefficient_weight
#print axioms ProfiniteDomain.LowerDimensionalMass.positive_geometric_bound
#print axioms ProfiniteDomain.LowerDimensionalMass.actual_fiber_mass_bound
