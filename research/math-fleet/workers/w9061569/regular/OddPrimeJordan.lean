import Mathlib

namespace Erdos552

/-- A scalar minus a nilpotent matrix has the same determinant as the scalar matrix. -/
theorem jordan_nilpotent_shift_det {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι K) (hN : IsNilpotent N) (a : K) :
    (a • (1 : Matrix ι ι K) - N).det = a ^ Fintype.card ι := by
  have hp : N.charpoly - Polynomial.X ^ Fintype.card ι = 0 := by
    obtain ⟨j, hj⟩ := N.isNilpotent_charpoly_sub_pow_of_isNilpotent hN
    by_contra h
    exact (pow_ne_zero j h) hj
  have hpoly := sub_eq_zero.mp hp
  have hs : a • (1 : Matrix ι ι K) = Matrix.scalar ι a := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar_apply, Matrix.one_apply]
    · simp [Matrix.scalar_apply, Matrix.one_apply, hij]
  rw [hs, ← Matrix.eval_charpoly, hpoly]
  simp

/-- The determinant parity obstruction applies to every nilpotent perturbation,
not merely to a scalar on an ordinary eigenspace. -/
theorem jordan_even_card_of_nilpotent_shift {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (T N : Matrix ι ι K) {a : K}
    (ha : ¬ IsSquare a) (hN : IsNilpotent N)
    (hT : T * T = a • (1 : Matrix ι ι K) - N) :
    Even (Fintype.card ι) := by
  have hdet : T.det * T.det = a ^ Fintype.card ι := by
    rw [← Matrix.det_mul, hT, jordan_nilpotent_shift_det N hN]
  rcases Nat.even_or_odd (Fintype.card ι) with heven | ⟨k, hk⟩
  · exact heven
  · exfalso
    apply ha
    have ha0 : a ≠ 0 := by
      intro h
      exact ha ⟨0, by simp [h]⟩
    have hk0 : a ^ k ≠ 0 := pow_ne_zero k ha0
    have hdim : Fintype.card ι = k + k + 1 := by simpa only [two_mul] using hk
    refine ⟨T.det / a ^ k, ?_⟩
    rw [div_mul_div_comm]
    apply (eq_div_iff_mul_eq (mul_ne_zero hk0 hk0)).2
    calc
      a * (a ^ k * a ^ k) = a ^ (k + k + 1) := by rw [pow_succ, pow_add, mul_comm]
      _ = a ^ Fintype.card ι := by rw [hdim]
      _ = T.det * T.det := hdet.symm

theorem jordan_even_finrank_of_nilpotent_shift {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T N : Module.End K V) {a : K} (ha : ¬ IsSquare a)
    (hN : IsNilpotent N) (hT : T * T = a • (1 : Module.End K V) - N) :
    Even (Module.finrank K V) := by
  classical
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis K V)
  have hn : IsNilpotent (e N) := by
    obtain ⟨j, hj⟩ := hN
    exact ⟨j, by rw [← map_pow, hj, map_zero]⟩
  have ht : e T * e T = a • 1 - e N := by
    simpa only [map_mul, map_sub, map_smul, map_one] using
      congrArg (fun f : Module.End K V => e f) hT
  simpa only [Fintype.card_fin] using jordan_even_card_of_nilpotent_shift (e T) (e N) ha hn ht

private theorem preserves_ker_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T N : Module.End K V) (h : Commute T N) (j : ℕ) :
    ∀ x ∈ LinearMap.ker (N ^ j), T x ∈ LinearMap.ker (N ^ j) := by
  intro x hx
  change (N ^ j) x = 0 at hx
  change ((N ^ j) * T) x = 0
  rw [(h.pow_right j).eq.symm]
  change T ((N ^ j) x) = 0
  rw [hx, map_zero]

/-- Every generalized eigenspace kernel has even dimension when the scalar is a
nonsquare. Applied on the centered regular-graph space with N = L - λ I. -/
theorem jordan_even_finrank_ker_pow_of_square_shift {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T N : Module.End K V) {a : K} (ha : ¬ IsSquare a)
    (hcomm : Commute T N) (hT : T * T = a • (1 : Module.End K V) - N)
    (j : ℕ) : Even (Module.finrank K (LinearMap.ker (N ^ j))) := by
  let W := LinearMap.ker (N ^ j)
  let tr : Module.End K W := T.restrict (preserves_ker_pow T N hcomm j)
  let nr : Module.End K W := N.restrict (preserves_ker_pow N N (Commute.refl N) j)
  have hpow (i : ℕ) (x : W) : (((nr ^ i) x : W) : V) = (N ^ i) (x : V) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ']
      change N ((((nr ^ i) x : W) : V)) = N ((N ^ i) (x : V))
      rw [ih]
  have hn : IsNilpotent nr := by
    refine ⟨j, ?_⟩
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (((nr ^ j) x : W) : V) = 0
    rw [hpow]
    exact x.property
  have ht : tr * tr = a • (1 : Module.End K W) - nr := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change T (T (x : V)) = a • (x : V) - N (x : V)
    exact congrArg (fun f : Module.End K V => f (x : V)) hT
  exact jordan_even_finrank_of_nilpotent_shift tr nr ha hn ht

theorem jordan_five_nonsquare_two : ¬ IsSquare (2 : ZMod 5) := by
  have h : ∀ x : ZMod 5, (2 : ZMod 5) ≠ x * x := by decide
  rintro ⟨x, hx⟩
  exact h x hx

theorem jordan_five_block_obstruction (u v : ℕ) (hu : Even u) (hv : Even v) :
    Even (2 + 4 + u) ∧ ¬ Even (4 + 5 + v) := by
  rcases hu with ⟨a, ha⟩
  rcases hv with ⟨b, hb⟩
  constructor
  · refine ⟨a + 3, ?_⟩
    omega
  · rintro ⟨c, hc⟩
    omega

end Erdos552

#print axioms Erdos552.jordan_nilpotent_shift_det
#print axioms Erdos552.jordan_even_card_of_nilpotent_shift
#print axioms Erdos552.jordan_even_finrank_of_nilpotent_shift
#print axioms Erdos552.jordan_even_finrank_ker_pow_of_square_shift
#print axioms Erdos552.jordan_five_nonsquare_two
#print axioms Erdos552.jordan_five_block_obstruction
