import W57SharpBuckets
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finset.Sort

namespace W57.CyclicSpacing

/-- The last-to-first step includes the missing turn at the argument cut. -/
noncomputable def gap {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  a (finRotate _ i) - a i + if i = Fin.last n then 2 * Real.pi else 0

theorem sum_gap {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ i, gap a i = 2 * Real.pi := by
  classical
  have hrotate : (∑ i : Fin (n + 1), a (finRotate (n + 1) i)) = ∑ i, a i :=
    Equiv.sum_comp (finRotate (n + 1)) a
  simp only [gap, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrotate, sub_self, zero_add]
  simp

/-- One pair of cyclically consecutive angular gaps has at most the mean sum.
The algebraic estimate itself works for any sequence of real lifts. -/
theorem exists_double_gap {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∃ i, gap a i + gap a (finRotate _ i) ≤ 4 * Real.pi / (n + 1 : ℝ) := by
  classical
  have total : ∑ i, (gap a i + gap a (finRotate _ i)) = 4 * Real.pi := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp, sum_gap]
    ring
  have mean : (∑ _i : Fin (n + 1), 4 * Real.pi / (n + 1 : ℝ)) = 4 * Real.pi := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [mean, total] at hlt
  exact (lt_irrefl _ hlt)

private theorem three_indices {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    i ≠ finRotate _ i ∧ i ≠ finRotate _ (finRotate _ i) ∧
      finRotate _ i ≠ finRotate _ (finRotate _ i) := by
  have step (u : Fin (n + 1)) : (finRotate _ u).val =
      if u.val = n then 0 else u.val + 1 := by
    rw [coe_finRotate]
    by_cases he : u = Fin.last n
    · simp [he]
    · have hv : u.val ≠ n := fun h => he (Fin.ext h)
      simp [he, hv]
  have base (a b c : ℕ) (ha : a ≤ n)
      (hb : b = if a = n then 0 else a + 1)
      (hc : c = if b = n then 0 else b + 1) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    split_ifs at hb hc <;> omega
  obtain ⟨h₁,h₂,h₃⟩ := base _ _ _ (Nat.le_of_lt_succ i.isLt) (step i) (step (finRotate _ i))
  exact ⟨fun h => h₁ (congrArg Fin.val h), fun h => h₂ (congrArg Fin.val h),
    fun h => h₃ (congrArg Fin.val h)⟩

private theorem exp_chord (u b : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |u - b| := by
  have h : Complex.exp ((u : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * Complex.exp (Complex.I * ((u - b : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = ‖Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((u-b : ℝ) : ℂ)) - 1)‖ := by
      rw [h, mul_sub, mul_one]
    _ = ‖Complex.exp (Complex.I * ((u-b : ℝ) : ℂ)) - 1‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ _ := by simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u-b))

private theorem dist_wrap {x y : ℂ} {D : ℝ} (hx : ‖x‖ = D) (hy : ‖y‖ = D) :
    dist x y ≤ D * (y.arg - x.arg + 2 * Real.pi) := by
  let b := y.arg + 2 * Real.pi
  have hper : Complex.exp ((b : ℂ) * Complex.I) = Complex.exp ((y.arg : ℂ) * Complex.I) := by
    dsimp [b]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hD : 0 ≤ D := hx ▸ norm_nonneg x
  have hpx := Complex.norm_mul_exp_arg_mul_I x
  have hpy := Complex.norm_mul_exp_arg_mul_I y
  rw [hx] at hpx
  rw [hy] at hpy
  have harg : x.arg ≤ b := by dsimp [b]; linarith [Complex.arg_le_pi x, Complex.neg_pi_lt_arg y]
  calc
    dist x y = ‖(D : ℂ) * (Complex.exp ((x.arg : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I))‖ := by
      rw [dist_eq_norm, mul_sub, hper, hpx, hpy]
    _ = D * ‖Complex.exp ((x.arg : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ := by
      rw [norm_mul]; simp [abs_of_nonneg hD]
    _ ≤ D * |x.arg - b| := mul_le_mul_of_nonneg_left (exp_chord x.arg b) hD
    _ = _ := by rw [abs_of_nonpos (sub_nonpos.mpr harg)]; dsimp [b]; ring

/-- The cyclically ordered circle points contain three distinct sites whose
two consecutive chords have the sharp mean-length bound. -/
theorem exists_short_chords (P : Finset ℂ) {D : ℝ} (hD : 0 ≤ D) (hsize : 3 ≤ P.card)
    (hnorm : ∀ z ∈ P, ‖z‖ = D) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (P.card : ℝ) * (dist x y + dist y z) ≤ 4 * Real.pi * D := by
  classical
  cases hm : P.card with
  | zero => omega
  | succ n =>
    let A := P.image Complex.arg
    have hA : A.card = n + 1 := by
      calc
        _ = P.card := Finset.card_image_of_injOn (by
          intro x hx y hy he
          exact Complex.ext_norm_arg ((hnorm x hx).trans (hnorm y hy).symm) he)
        _ = _ := hm
    let a := A.orderEmbOfFin hA
    have pre (i : Fin (n + 1)) : ∃ z ∈ P, z.arg = a i :=
      Finset.mem_image.mp (A.orderEmbOfFin_mem hA i)
    choose p hp harg using pre
    have hinj : Function.Injective p := by
      intro i j he
      apply a.injective
      rw [← harg i, ← harg j, he]
    have hstep (i : Fin (n + 1)) : dist (p i) (p (finRotate _ i)) ≤ D * gap a i := by
      by_cases h : i = Fin.last n
      · have hd := dist_wrap (hnorm _ (hp i)) (hnorm _ (hp (finRotate _ i)))
        simpa only [gap, if_pos h, harg] using hd
      · have ha : a i ≤ a (finRotate _ i) := a.monotone ((lt_finRotate_iff_ne_last i).mpr h).le
        have hd := ArcBuckets.dist_le_radius_mul_arg_sub (hnorm _ (hp (finRotate _ i))) (hnorm _ (hp i))
        rw [harg, harg, abs_of_nonneg (sub_nonneg.mpr ha), dist_comm] at hd
        simpa only [gap, if_neg h, add_zero] using hd
    obtain ⟨i,hi⟩ := exists_double_gap a
    have hj := hstep i
    have hk := hstep (finRotate _ i)
    have hshort : dist (p i) (p (finRotate _ i)) + dist (p (finRotate _ i)) (p (finRotate _ (finRotate _ i)))
        ≤ D * (4 * Real.pi / (n + 1 : ℝ)) := by
      calc
        _ ≤ D * gap a i + D * gap a (finRotate _ i) := add_le_add hj hk
        _ = _ := (mul_add _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hi hD
    obtain ⟨h₁,h₂,h₃⟩ := three_indices (show 2 ≤ n by omega) i
    refine ⟨_,hp i,_,hp (finRotate _ i),_,hp (finRotate _ (finRotate _ i)),
      fun h => h₁ (hinj h), fun h => h₂ (hinj h), fun h => h₃ (hinj h), ?_⟩
    rw [← mul_div_assoc] at hshort
    have hmpos : (0 : ℝ) < n + 1 := by positivity
    have h := (le_div_iff₀ hmpos).1 hshort
    push_cast
    nlinarith only [h]

end W57.CyclicSpacing

#print axioms W57.CyclicSpacing.exists_short_chords
