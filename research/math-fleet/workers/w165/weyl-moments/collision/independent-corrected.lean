import OMAReductions.R_OpenQuantumProblem35_ame_8_6_open_R1
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators

-- Credit: @tharunekam. Character criterion: A. J. Scott, F. Huber and M. Grassl.

open scoped BigOperators
open OpenQuantumProblem35

namespace WeylMoment

private noncomputable def coord {d : ℕ} (b x : Fin d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((b.val * x.val : ℕ) : ℂ)) / (d : ℂ))

noncomputable def phase {m d : ℕ} (b x : Config m d) : ℂ :=
  ∏ i : Fin m, Complex.exp (2 * Real.pi * Complex.I *
    ((((b i).val * (x i).val : ℕ) : ℂ)) / (d : ℂ))

private theorem coord_eq_std (n : ℕ) (b x : Fin (n+1)) :
    coord b x = ZMod.stdAddChar (N := n+1) ((b : ZMod (n+1)) * (x : ZMod (n+1))) := by
  have hb : (b.val : ZMod (n+1)) = b := ZMod.natCast_zmod_val (n := n+1) b
  have hx : (x.val : ZMod (n+1)) = x := ZMod.natCast_zmod_val (n := n+1) x
  simpa only [coord, Int.cast_natCast, Nat.cast_mul, hb, hx] using
    (ZMod.stdAddChar_coe (N := n+1) ((b.val*x.val : ℕ) : ℤ)).symm

private theorem star_std {d : ℕ} [NeZero d] (t : ZMod d) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change star ((ZMod.toCircle t : Circle) : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle t)).symm

private theorem coord_orth {d : ℕ} (hd : 2 ≤ d) (x y : Fin d) :
    (∑ b : Fin d, coord b x * star (coord b y)) =
      if x=y then (d : ℂ) else 0 := by
  cases d with
  | zero => omega
  | succ n =>
    have term (b : Fin (n+1)) :
        coord b x * star (coord b y) =
          ZMod.stdAddChar (N := n+1) ((b : ZMod (n+1)) * ((x : ZMod (n+1)) - y)) := by
      simp only [coord_eq_std, star_std, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    simp_rw [term]
    have h := AddChar.sum_mulShift (R := ZMod (n+1)) (ψ := ZMod.stdAddChar (N := n+1)) ((x : ZMod (n+1)) - y) (ZMod.isPrimitive_stdAddChar (n+1))
    by_cases e : x=y
    · subst y
      simpa [ZMod.card] using h
    · have ne : (x : ZMod (n+1)) - y ≠ 0 := sub_ne_zero.mpr e
      simpa [ne, e, ZMod.card] using h

theorem character_orthogonality {m d : ℕ} (hd : 2 ≤ d) (x y : Config m d) :
    (∑ b : Config m d, phase b x * star (phase b y)) =
      if x = y then ((d ^ m : ℕ) : ℂ) else 0 := by
  classical
  change (∑ b : Fin m → Fin d, (∏ i, coord (b i) (x i)) * star (∏ i, coord (b i) (y i))) = _
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Fin m => fun b : Fin d => coord b (x i) * star (coord b (y i)))]
  simp_rw [coord_orth hd]
  by_cases h : x=y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (fun he => h (funext he))
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

end WeylMoment

namespace WeylMoment
open OpenQuantumProblem35
open scoped BigOperators

theorem config_recombine {n m d : ℕ} (hm : m ≤ n) (x : Config n d) :
    combineFirst m hm (fun i => x (leftIndex hm i)) (fun i => x (rightIndex hm i)) = x := by
  funext j
  by_cases hj : j.val < m
  · simp [combineFirst, hj, leftIndex]
  · simp only [combineFirst, dif_neg hj]
    apply congrArg x
    apply Fin.ext
    exact Nat.add_sub_of_le (Nat.le_of_not_gt hj)

def configJoinEquiv {n m d : ℕ} (hm : m ≤ n) :
    (Config m d × Config (n-m) d) ≃ Config n d where
  toFun p := combineFirst m hm p.1 p.2
  invFun x := (fun i => x (leftIndex hm i), fun i => x (rightIndex hm i))
  left_inv p := by
    apply Prod.ext
    · funext i
      exact combineFirst_leftIndex hm p.1 p.2 i
    · funext i
      exact combineFirst_rightIndex hm p.1 p.2 i
  right_inv := config_recombine hm

theorem sum_config_split {n m d : ℕ} (hm : m ≤ n) (g : Config n d → ℂ) :
    (∑ x, g x) = ∑ y : Config m d, ∑ z : Config (n-m) d, g (combineFirst m hm y z) := by
  classical
  calc
    (∑ x, g x) = ∑ p : Config m d × Config (n-m) d, g (combineFirst m hm p.1 p.2) := by
      symm
      exact Fintype.sum_bijective (configJoinEquiv (d := d) hm) (configJoinEquiv (d := d) hm).bijective
        _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

def shift {m d : ℕ} (hd : 2 ≤ d) (a y : Config m d) : Config m d :=
  fun i => ⟨((y i).val + (a i).val) % d, Nat.mod_lt _ (by omega)⟩

theorem shift_combine {n m d : ℕ} (hd : 2 ≤ d) (hm : m ≤ n)
    (a y : Config m d) (z : Config (n-m) d) :
    (fun j : Fin n =>
      if hj : j.val < m then
        (⟨(((combineFirst m hm y z) j).val + (a ⟨j.val, hj⟩).val) % d,
          Nat.mod_lt _ (by omega)⟩ : Fin d)
      else combineFirst m hm y z j) = combineFirst m hm (shift hd a y) z := by
  funext j
  by_cases hj : j.val < m <;> simp [combineFirst, shift, hj]

theorem shift_of_zero_values {m d : ℕ} (hd : 2 ≤ d) (a v : Config m d)
    (h : ∀ i, (a i).val = 0) : shift hd a v = v := by
  funext i
  apply Fin.ext
  change ((v i).val + (a i).val) % d = (v i).val
  rw [h i, Nat.add_zero, Nat.mod_eq_of_lt (v i).isLt]

theorem exists_shift {m d : ℕ} (hd : 2 ≤ d) (u v : Config m d) :
    ∃ a : Config m d, shift hd a v = u := by
  let a : Config m d := fun i => ⟨((u i).val + d - (v i).val) % d, Nat.mod_lt _ (by omega)⟩
  refine ⟨a, ?_⟩
  funext i
  apply Fin.ext
  change ((v i).val + (((u i).val + d - (v i).val) % d)) % d = (u i).val
  rw [Nat.add_mod_mod, Nat.add_sub_of_le (by have := (v i).isLt; omega),
    Nat.add_mod_right, Nat.mod_eq_of_lt (u i).isLt]

end WeylMoment

open OpenQuantumProblem35
open scoped BigOperators
noncomputable section

namespace WeylMoment

/-- Summing the weighted moments against a conjugate character isolates one coefficient. -/
theorem invert_moments {B X : Type*} [Fintype B] [Fintype X] [DecidableEq X]
    (χ : B → X → ℂ) (D : ℂ)
    (orth : ∀ x y, (∑ b, χ b x * star (χ b y)) = if x = y then D else 0)
    (f : X → ℂ) (y : X) :
    (∑ b, (∑ x, χ b x * f x) * star (χ b y)) = D * f y := by
  classical
  calc
    _ = ∑ b, ∑ x, (χ b x * star (χ b y)) * f x := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x, (∑ b, χ b x * star (χ b y)) * f x := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = ∑ x, (if x = y then D else 0) * f x := by
      exact Finset.sum_congr rfl (fun x _ => congrArg (fun c : ℂ => c * f x) (orth x y))
    _ = D * f y := by simp [ite_mul]

/-- The trivial Weyl expectation is the squared Hilbert norm. -/
theorem total_mass {n d : ℕ} (ψ : StateVector n d) (hψ : IsNormalized ψ) :
    (∑ x : Config n d, star (ψ x) * ψ x) = 1 := by
  have mass : (∑ x : Config n d, ‖ψ x‖ ^ 2) = 1 := by
    simpa only [EuclideanSpace.norm_sq_eq] using (isNormalized_iff_norm_sq_eq_one ψ).mp hψ
  calc
    _ = ∑ x : Config n d, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Complex.star_def, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    _ = 1 := by exact_mod_cast mass

end WeylMoment

namespace WeylMoment

open OpenQuantumProblem35
open scoped BigOperators

/-- The identity translation fixes every local configuration. -/
private theorem shift_zero_local {m d : ℕ} [NeZero d] (hd : 2 ≤ d) (y : Config m d) :
    shift hd (0 : Config m d) y = y := by
  funext i
  apply Fin.ext
  change ((y i).val + 0) % d = (y i).val
  simp [Nat.mod_eq_of_lt (y i).isLt]

private theorem phase_zero_local {m d : ℕ} [NeZero d] (y : Config m d) :
    phase (0 : Config m d) y = 1 := by
  simp [phase]

/-- A pair of configurations which is not the identity has a nontrivial coordinate. -/
private theorem nontrivial_coordinate {m d : ℕ} [NeZero d] (a b : Config m d)
    (h : ¬ (a = 0 ∧ b = 0)) : ∃ i, (a i).val ≠ 0 ∨ (b i).val ≠ 0 := by
  by_contra! hz
  apply h
  constructor
  · funext i
    apply Fin.ext
    exact (hz i).1
  · funext i
    apply Fin.ext
    exact (hz i).2

end WeylMoment

open OpenQuantumProblem35 WeylMoment
open scoped BigOperators

/-- The Weyl moments determine every entry of the reduced state by finite Fourier inversion.
The character criterion is due to Scott and to Huber and Grassl. -/
theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_6_open_R1.H2 := by
  classical
  intro n d m hd hm ψ hψ hW
  haveI : NeZero d := ⟨by omega⟩
  let R : Config m d → Config m d → ℂ := fun a y =>
    reducedDensityFirst m hm ψ (shift hd a y) y
  let M : Config m d → Config m d → ℂ := fun a b =>
    ∑ x : Config n d, star (ψ x) *
      phase b (fun i => x (leftIndex hm i)) *
      ψ (fun j => if hj : j.val < m then
        ⟨((x j).val + (a ⟨j.val, hj⟩).val) % d, Nat.mod_lt _ (by omega)⟩ else x j)
  have transform (a b : Config m d) : M a b = ∑ y, phase b y * R a y := by
    dsimp only [M]
    rw [sum_config_split hm]
    refine Finset.sum_congr rfl ?_
    intro y _
    dsimp only [R, reducedDensityFirst]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro z _
    simp only [combineFirst_leftIndex, shift_combine hd hm a y z]
    ring
  have identity_moment : M 0 0 = 1 := by
    have trivial (x : Config n d) :
        (fun j : Fin n => if hj : j.val < m then
          (⟨((x j).val + ((0 : Config m d) ⟨j.val, hj⟩).val) % d,
            Nat.mod_lt _ (by omega)⟩ : Fin d) else x j) = x := by
      funext j
      split_ifs
      · apply Fin.ext
        change ((x j).val + 0) % d = (x j).val
        simp [Nat.mod_eq_of_lt (x j).isLt]
      · rfl
    simpa only [M, phase_zero_local, trivial, mul_one] using total_mass ψ hψ
  have coeff (a b : Config m d) :
      (∑ y, phase b y * R a y) = if a = 0 ∧ b = 0 then 1 else 0 := by
    rw [← transform]
    split_ifs with hab
    · rcases hab with ⟨rfl, rfl⟩
      exact identity_moment
    · exact hW a b (nontrivial_coordinate a b hab)
  let D : ℂ := ((d ^ m : ℕ) : ℂ)
  have hD : D ≠ 0 := by
    dsimp only [D]
    exact_mod_cast (pow_ne_zero m (show d ≠ 0 by omega))
  have recover (a y : Config m d) : D * R a y = if a = 0 then 1 else 0 := by
    rw [← invert_moments phase D (character_orthogonality hd) (R a) y]
    simp_rw [coeff]
    by_cases ha : a = 0
    · simp [ha, ite_mul, phase_zero_local]
    · simp [ha]
  change reducedDensityFirst m hm ψ = maximallyMixed m d
  apply Matrix.ext
  intro u v
  rw [maximallyMixed_apply, card_config]
  by_cases huv : u = v
  · subst u
    rw [if_pos rfl]
    have h : D * reducedDensityFirst m hm ψ v v = 1 := by
      simpa [R, shift_zero_local] using recover (0 : Config m d) v
    change reducedDensityFirst m hm ψ v v = D⁻¹
    apply (mul_left_cancel₀ hD)
    rw [h, mul_inv_cancel₀ hD]
  · rw [if_neg huv]
    obtain ⟨a, ha⟩ := exists_shift hd u v
    have hne : a ≠ 0 := by
      rintro rfl
      exact huv (ha.symm.trans (shift_zero_local hd v))
    have h := recover a v
    simp only [if_neg hne, R, ha] at h
    exact (mul_eq_zero.mp h).resolve_left hD
