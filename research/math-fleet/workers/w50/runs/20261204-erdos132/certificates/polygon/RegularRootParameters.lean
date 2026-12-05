import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

namespace Erdos132.RegularRootParameters

noncomputable def direction (n p : ℕ) (j : Fin n) : ℂ :=
  Complex.exp ((((2 * (j.val : ℝ) + (p : ℝ)) * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def halfTurn (n : ℕ) : ℂ :=
  Complex.exp (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def powerRoots (n : ℕ) : Set ℂ := {z | z ^ n = 1}

def rootValue {n : ℕ} (u : rootsOfUnity n ℂ) : ℂ := ((u : ℂˣ) : ℂ)

noncomputable def quotientValue {n m : ℕ} (q : rootsOfUnity n ℂ × rootsOfUnity m ℂ) : ℂ :=
  rootValue q.1 / rootValue q.2

theorem rootValue_pow {n : ℕ} (u : rootsOfUnity n ℂ) : rootValue u ^ n = 1 := by
  have h : (u : ℂˣ) ^ n = 1 := u.property
  simpa only [rootValue, Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun v : ℂˣ => (v : ℂ)) h

theorem direction_as_power (n : ℕ) (j : Fin n) :
    direction n 0 j = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) ^ j.val := by
  rw [← Complex.exp_nat_mul]
  unfold direction
  congr 1
  push_cast
  ring

theorem range_direction_zero {n : ℕ} (hn : 0 < n) :
    Set.range (direction n 0) = powerRoots n := by
  letI : NeZero n := ⟨hn.ne'⟩
  have primitive := Complex.isPrimitiveRoot_exp n hn.ne'
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    change direction n 0 j ^ n = 1
    rw [direction_as_power, ← pow_mul, Nat.mul_comm j.val n, pow_mul,
      primitive.pow_eq_one, one_pow]
  · intro hz
    have hz' : z ^ n = 1 := hz
    obtain ⟨j, hj, h⟩ := primitive.eq_pow_of_pow_eq_one hz'
    exact ⟨⟨j, hj⟩, (direction_as_power n ⟨j, hj⟩).trans h⟩

theorem direction_zero_eq_one {n : ℕ} (hn : 0 < n) (j : Fin n) :
    direction n 0 j = 1 ↔ j.val = 0 := by
  rw [direction_as_power, (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one_iff_dvd]
  constructor
  · intro hd
    by_contra h
    exact (Nat.not_le_of_gt j.isLt) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
  · intro hj
    rw [hj]
    exact dvd_zero n

theorem quotient_roots {n m : ℕ} (hn : 0 < n) (hmn : m ∣ n) :
    Set.range (@quotientValue n m) = powerRoots n := by
  letI : NeZero n := ⟨hn.ne'⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    have mem : (q.2 : ℂˣ) ∈ rootsOfUnity n ℂ :=
      (rootsOfUnity_le_of_dvd (M := ℂ) hmn) q.2.property
    have hv : rootValue q.2 ^ n = 1 :=
      rootValue_pow (⟨(q.2 : ℂˣ), mem⟩ : rootsOfUnity n ℂ)
    change (rootValue q.1 / rootValue q.2) ^ n = 1
    rw [div_pow, rootValue_pow, hv, div_one]
  · intro hz
    have h : z ^ n = 1 := hz
    refine ⟨(rootsOfUnity.mkOfPowEq z h, 1), ?_⟩
    simp [quotientValue, rootValue]

private theorem range_mul {ι : Type*} (t : ℂ) (f : ι → ℂ) :
    Set.range (fun x => t * f x) = (fun z : ℂ => t * z) '' Set.range f := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨f i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

theorem translated_powerRoots (n : ℕ) (t : ℂ) (ht : t ≠ 0) :
    (fun z : ℂ => t * z) '' powerRoots n = {z | z ^ n = t ^ n} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change (t * w) ^ n = t ^ n
    have hw' : w ^ n = 1 := hw
    rw [mul_pow, hw', mul_one]
  · intro hz
    have hz' : z ^ n = t ^ n := hz
    refine ⟨z / t, ?_, ?_⟩
    · change (z / t) ^ n = 1
      rw [div_pow, hz', div_self (pow_ne_zero _ ht)]
    · field_simp [ht] <;> ring

theorem halfTurn_pow {n : ℕ} (hn : 0 < n) : halfTurn n ^ n = -1 := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    halfTurn n ^ n =
        Complex.exp ((n : ℂ) * (((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)) :=
      (Complex.exp_nat_mul _ n).symm
    _ = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      congr 1
      push_cast
      field_simp [hnc] <;> ring
    _ = -1 := Complex.exp_pi_mul_I

theorem halfTurn_mul (n : ℕ) (j : Fin n) :
    halfTurn n * direction n 0 j = direction n 1 j := by
  unfold halfTurn direction
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem range_direction_one {n : ℕ} (hn : 0 < n) :
    Set.range (direction n 1) = {z : ℂ | z ^ n = -1} := by
  have h : direction n 1 = fun j => halfTurn n * direction n 0 j :=
    funext (fun j => (halfTurn_mul n j).symm)
  have hne : halfTurn n ≠ 0 := Complex.exp_ne_zero _
  rw [h, range_mul, range_direction_zero hn, translated_powerRoots n _ hne, halfTurn_pow hn]

theorem quotient_coset_or {n m : ℕ} (hn : 0 < n) (hmn : m ∣ n)
    (t : ℂ) (ht : t ^ (2 * n) = 1) :
    Set.range (fun q : rootsOfUnity n ℂ × rootsOfUnity m ℂ => t * quotientValue q) =
        Set.range (direction n 0) ∨
    Set.range (fun q : rootsOfUnity n ℂ × rootsOfUnity m ℂ => t * quotientValue q) =
        Set.range (direction n 1) := by
  have hpos : 0 < 2 * n := Nat.mul_pos (by decide) hn
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_pow hpos.ne'] at ht
    exact zero_ne_one ht
  have sq : (t ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 2]
    exact ht
  have prod : (t ^ n - 1) * (t ^ n + 1) = 0 := by linear_combination sq
  rw [range_mul, quotient_roots hn hmn, translated_powerRoots n t ht0,
    range_direction_zero hn, range_direction_one hn]
  rcases mul_eq_zero.mp prod with h | h
  · left
    have e : t ^ n = 1 := by linear_combination h
    simp only [powerRoots, e]
  · right
    have e : t ^ n = -1 := by linear_combination h
    rw [e]

theorem nonidentity_root_parameters {n : ℕ} (hn : 0 < n) :
    Set.range (fun u : {u : rootsOfUnity n ℂ // u ≠ 1} => rootValue u.val) =
      (direction n 0) '' {j : Fin n | j.val ≠ 0} := by
  letI : NeZero n := ⟨hn.ne'⟩
  have ne_value (u : rootsOfUnity n ℂ) (hu : u ≠ 1) : rootValue u ≠ 1 := by
    intro he
    apply hu
    apply Subtype.ext
    apply Units.ext
    exact he
  ext z
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    have hmem : rootValue u ∈ Set.range (direction n 0) := by
      rw [range_direction_zero hn]
      exact rootValue_pow u
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ?_, hj⟩
    intro hzero
    exact ne_value u hu (hj.symm.trans ((direction_zero_eq_one hn j).mpr hzero))
  · rintro ⟨j, hj, rfl⟩
    have hz : direction n 0 j ^ n = 1 := by
      have h : direction n 0 j ∈ Set.range (direction n 0) := ⟨j, rfl⟩
      rw [range_direction_zero hn] at h
      exact h
    let u := rootsOfUnity.mkOfPowEq (direction n 0 j) hz
    have hu : u ≠ 1 := by
      intro e
      have he : direction n 0 j = 1 := by
        simpa [u, rootValue] using congrArg rootValue e
      exact hj ((direction_zero_eq_one hn j).mp he)
    exact ⟨⟨u, hu⟩, rfl⟩

end Erdos132.RegularRootParameters
#print axioms Erdos132.RegularRootParameters.quotient_roots
#print axioms Erdos132.RegularRootParameters.range_direction_zero
#print axioms Erdos132.RegularRootParameters.range_direction_one
#print axioms Erdos132.RegularRootParameters.quotient_coset_or
#print axioms Erdos132.RegularRootParameters.nonidentity_root_parameters
