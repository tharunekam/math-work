import QuadraticResidual
import Mathlib

/-! Counting residue classes in one wheel progression gives uniform upper bounds for maximal covers. -/

namespace Fleet687.AffineCapacity

open Finset Nat

/-- The number of times one residue can occur among H consecutive indices. -/
def capacity (H p : ℕ) : ℕ := (H - 1) / p + 1

/-- Charge each index to its modulus and its quotient. Two indices in the same
slot have both the same quotient and the same residue. -/
theorem interval_capacity {H : ℕ} (primes : Finset ℕ) (owner : Fin H → ℕ)
    (member : ∀ i, owner i ∈ primes)
    (same_class : ∀ i j, owner i = owner j → i.val ≡ j.val [MOD owner i]) :
    H ≤ ∑ p ∈ primes, capacity H p := by
  classical
  let slots := primes.sigma (fun p => range (capacity H p))
  let place (i : Fin H) : slots :=
    ⟨⟨owner i, i.val / owner i⟩, mem_sigma.mpr ⟨member i, mem_range.mpr (by
      have bound : i.val ≤ H - 1 := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right bound))⟩⟩
  have injective : Function.Injective place := by
    intro i j equal
    have p : owner i = owner j := congrArg (fun v : slots => v.val.1) equal
    have q := congrArg (fun v : slots => v.val.2) equal
    change i.val / owner i = j.val / owner j at q
    rw [← p] at q
    have r := same_class i j p
    change i.val % owner i = j.val % owner i at r
    apply Fin.ext
    calc
      i.val = i.val % owner i + owner i * (i.val / owner i) := (Nat.mod_add_div _ _).symm
      _ = j.val % owner i + owner i * (j.val / owner i) := by rw [r, q]
      _ = j.val := Nat.mod_add_div _ _
  have count := Fintype.card_le_of_injective place injective
  simpa only [Fintype.card_fin, Fintype.card_coe, slots, Finset.card_sigma, Finset.card_range] using count

/-- A completely computable upper bound. After the small-prime CRT shift, a
prime above z occupies only one index residue in a progression of step z#. -/
theorem covered_lt_wheel_window {x y z H : ℕ} (covered : Green46.IsCoveredByResidues x y)
    (budget : ∑ p ∈ (primesLE x).filter (fun p => z < p), capacity H p < H) :
    y < H * primorial z := by
  classical
  obtain ⟨a, cover⟩ := covered
  by_contra! too_long
  let D := primorial z
  have dp : 0 < D := primorial_pos z
  have nonzero : ∀ p ∈ primesLE z, (fun q : ℕ => q) p ≠ 0 :=
    fun _ hp => (prime_of_mem_primesLE hp).ne_zero
  have pairwise : Set.Pairwise (primesLE z : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun _ hp _ hq ne => (Nat.coprime_primes (prime_of_mem_primesLE hp) (prime_of_mem_primesLE hq)).mpr ne
  obtain ⟨shift, aligns⟩ := Nat.chineseRemainderOfFinset a (fun q : ℕ => q) (primesLE z) nonzero pairwise
  let base := shift % D + 1
  let site (i : Fin H) := base + i.val * D
  have inside (i : Fin H) : site i ∈ Icc 1 y := by
    have upper : base ≤ D := Nat.succ_le_of_lt (Nat.mod_lt shift dp)
    apply mem_Icc.mpr
    refine ⟨by dsimp [site, base]; omega, ?_⟩
    calc
      site i ≤ D + i.val * D := Nat.add_le_add_right upper _
      _ = (i.val + 1) * D := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ H * D := Nat.mul_le_mul_right _ i.isLt
      _ ≤ y := too_long
  choose owner bound prime hit using fun i : Fin H => cover (site i) (inside i)
  have large (i : Fin H) : z < owner i := by
    by_contra! small
    have divides : owner i ∣ D := (prime i).dvd_primorial_iff.mpr small
    have base_class : base ≡ a (owner i) + 1 [MOD owner i] :=
      (((Nat.mod_modEq shift D).of_dvd divides).trans
        (aligns _ (mem_primesLE.mpr ⟨small, prime i⟩))).add_right 1
    have zero : i.val * D ≡ 0 [MOD owner i] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right divides i.val)
    have anchored : site i ≡ base [MOD owner i] := by
      simpa only [Nat.add_zero] using zero.add_left base
    have consecutive : a (owner i) ≡ a (owner i) + 1 [MOD owner i] :=
      ((hit i).symm.trans anchored).trans base_class
    have impossible : owner i ∣ 1 := by simpa using consecutive.dvd'
    exact (prime i).not_dvd_one impossible
  have assigned (i : Fin H) : owner i ∈ (primesLE x).filter (fun p => z < p) :=
    mem_filter.mpr ⟨mem_primesLE.mpr ⟨bound i, prime i⟩, large i⟩
  have same (i j : Fin H) (equal : owner i = owner j) : i.val ≡ j.val [MOD owner i] := by
    have latter : site j ≡ a (owner i) [MOD owner i] := by simpa only [equal] using hit j
    have sites := (hit i).trans latter.symm
    have products := Nat.ModEq.add_left_cancel' base sites
    have cop : (owner i).Coprime D := (prime i).coprime_iff_not_dvd.mpr fun divides =>
      (not_le_of_gt (large i)) ((prime i).dvd_primorial_iff.mp divides)
    exact Nat.ModEq.cancel_right_of_coprime cop.gcd_eq_one products
  exact (Nat.not_lt_of_ge (interval_capacity _ owner assigned same)) budget

theorem Y_lt_wheel_window {x z H : ℕ}
    (budget : ∑ p ∈ (primesLE x).filter (fun p => z < p), capacity H p < H) :
    Erdos687.Y x < H * primorial z :=
  covered_lt_wheel_window (Fleet687.Quadratic.attained x) budget

theorem Y_lt_wheel_window_of_le {x X z H : ℕ} (le : x ≤ X)
    (budget : ∑ p ∈ (primesLE X).filter (fun p => z < p), capacity H p < H) :
    Erdos687.Y x < H * primorial z := by
  obtain ⟨a, cover⟩ := Fleet687.Quadratic.attained x
  refine covered_lt_wheel_window (x := X) ?_ budget
  refine ⟨a, ?_⟩
  intro n hn
  obtain ⟨p, bound, prime, hit⟩ := cover n hn
  exact ⟨p, bound.trans le, prime, hit⟩

/-- A reciprocal-prime tail at most one half leaves an explicit admissible
index window with two slots per remaining prime, plus one. -/
theorem capacity_budget_of_inverse_sum (P : Finset ℕ)
    (mass : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 1 / 2) :
    ∑ p ∈ P, capacity (2 * P.card + 1) p < 2 * P.card + 1 := by
  let A : ℝ := ((2 * P.card : ℕ) : ℝ)
  have each (p : ℕ) :
      (capacity (2 * P.card + 1) p : ℝ) ≤ A * (p : ℝ)⁻¹ + 1 := by
    simp only [capacity, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    refine add_le_add ?_ (le_refl (1 : ℝ))
    simpa only [A, div_eq_mul_inv] using
      (Nat.cast_div_le (α := ℝ) (m := 2 * P.card) (n := p))
  have tally : ((∑ p ∈ P, capacity (2 * P.card + 1) p : ℕ) : ℝ) ≤ A := by
    calc
      _ = ∑ p ∈ P, (capacity (2 * P.card + 1) p : ℝ) := by simp only [Nat.cast_sum]
      _ ≤ ∑ p ∈ P, (A * (p : ℝ)⁻¹ + 1) := sum_le_sum fun p _ => each p
      _ = A * (∑ p ∈ P, (p : ℝ)⁻¹) + P.card := by
        rw [sum_add_distrib, Finset.mul_sum]
        simp
      _ ≤ A * (1 / 2) + P.card :=
        add_le_add (mul_le_mul_of_nonneg_left mass (show 0 ≤ A from Nat.cast_nonneg _))
          (le_refl (P.card : ℝ))
      _ = A := by dsimp [A]; push_cast; ring
  have natural : (∑ p ∈ P, capacity (2 * P.card + 1) p) ≤ 2 * P.card := by
    dsimp only [A] at tally
    exact_mod_cast tally
  exact Nat.lt_succ_of_le natural

theorem Y_lt_reciprocal_wheel {x z : ℕ}
    (mass : (∑ p ∈ (primesLE x).filter (fun p => z < p), (p : ℝ)⁻¹) ≤ 1 / 2) :
    Erdos687.Y x < (2 * ((primesLE x).filter (fun p => z < p)).card + 1) * primorial z :=
  Y_lt_wheel_window (capacity_budget_of_inverse_sum _ mass)

end Fleet687.AffineCapacity

#print axioms Fleet687.AffineCapacity.interval_capacity
#print axioms Fleet687.AffineCapacity.covered_lt_wheel_window
#print axioms Fleet687.AffineCapacity.Y_lt_wheel_window
#print axioms Fleet687.AffineCapacity.Y_lt_wheel_window_of_le
#print axioms Fleet687.AffineCapacity.capacity_budget_of_inverse_sum
#print axioms Fleet687.AffineCapacity.Y_lt_reciprocal_wheel
