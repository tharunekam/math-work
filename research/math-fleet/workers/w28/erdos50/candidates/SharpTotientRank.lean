import Mathlib

/-! Ordered-product comparison for the sharp rational gap in the Erdős 50 notes.
    Mathematical result: Pace Nielsen, Math. Comp. 84 (2015), Lemma 1.2.
    This proof uses log t ≤ t − 1 and finite summation by parts. -/

namespace MathFleet.W28.OrderedEuler

private noncomputable def factor (p : ℝ) := (p - 1) / p

private theorem factor_pos {p : ℝ} (h : 1 < p) : 0 < factor p :=
  div_pos (sub_pos.mpr h) (by linarith)

private theorem log_tangent {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    (Real.log p - Real.log q) / (p - 1) ≤
      Real.log (factor p) - Real.log (factor q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  have hx := Real.log_le_sub_one_of_pos (div_pos (factor_pos hq) (factor_pos hp))
  have hy := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  have avg : (p - 1) * (factor q / factor p - 1) + (p / q - 1) = 0 := by
    unfold factor
    field_simp [hp0.ne', hq0.ne', hpm.ne'] <;> ring
  have h := add_le_add (mul_le_mul_of_nonneg_left hx hpm.le) hy
  rw [avg, Real.log_div (factor_pos hq).ne' (factor_pos hp).ne',
    Real.log_div hp0.ne' hq0.ne'] at h
  apply (div_le_iff₀ hpm).2
  nlinarith only [h]

private theorem weighted_prefix (z w : ℕ → ℝ) (n : ℕ) (hw : Antitone w)
    (hz : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, z i) :
    w n * (∑ i ∈ Finset.range n, z i) ≤ ∑ i ∈ Finset.range n, w i * z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hold := ih (fun k hk => hz k (by omega))
    have hnew := mul_le_mul_of_nonneg_right (hw (Nat.le_succ n)) (hz (n+1) le_rfl)
    refine hnew.trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    exact add_le_add hold le_rfl

private theorem log_product (u : ℕ → ℝ) (hu : ∀ i, 0 < u i) (n : ℕ) :
    Real.log (∏ i ∈ Finset.range n, u i) = ∑ i ∈ Finset.range n, Real.log (u i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.log_mul
      (ne_of_gt (Finset.prod_pos fun i _ => hu i)) (hu n).ne', ih]

/-- Prefix product dominance reverses the total loss from the Euler factors.
The reference bases can be arbitrary positive reals greater than one. -/
theorem prefix_product_euler_comparison (n : ℕ) (p q : ℕ → ℝ)
    (hp : ∀ i, 1 < p i) (hq : ∀ i, 1 < q i) (hs : Monotone p)
    (hprefix : ∀ k ≤ n, (∏ i ∈ Finset.range k, q i) ≤ ∏ i ∈ Finset.range k, p i) :
    (∏ i ∈ Finset.range n, ((q i - 1) / q i)) ≤
      ∏ i ∈ Finset.range n, ((p i - 1) / p i) := by
  let z (i : ℕ) := Real.log (p i) - Real.log (q i)
  let w (i : ℕ) := 1 / (p i - 1)
  have hpp (i : ℕ) : 0 < p i := lt_trans zero_lt_one (hp i)
  have hqq (i : ℕ) : 0 < q i := lt_trans zero_lt_one (hq i)
  have hz (k : ℕ) (hk : k ≤ n) : 0 ≤ ∑ i ∈ Finset.range k, z i := by
    dsimp only [z]
    rw [Finset.sum_sub_distrib, ← log_product p hpp, ← log_product q hqq]
    exact sub_nonneg.mpr (Real.log_le_log (Finset.prod_pos fun i _ => hqq i) (hprefix k hk))
  have hw : Antitone w := fun i j h => one_div_le_one_div_of_le
    (sub_pos.mpr (hp i)) (sub_le_sub_right (hs h) 1)
  have pos : 0 ≤ ∑ i ∈ Finset.range n, w i * z i :=
    (mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr (hp n).le)) (hz n le_rfl)).trans
      (weighted_prefix z w n hw hz)
  have comparison : (∑ i ∈ Finset.range n, w i * z i) ≤
      ∑ i ∈ Finset.range n, (Real.log (factor (p i)) - Real.log (factor (q i))) := by
    apply Finset.sum_le_sum
    intro i _
    simpa only [w, z, div_eq_mul_inv, one_mul, mul_comm] using log_tangent (hp i) (hq i)
  have finalLog := pos.trans comparison
  rw [Finset.sum_sub_distrib, ← log_product (fun i => factor (p i)) (fun i => factor_pos (hp i)),
    ← log_product (fun i => factor (q i)) (fun i => factor_pos (hq i))] at finalLog
  exact (Real.log_le_log_iff (Finset.prod_pos fun i _ => factor_pos (hq i))
    (Finset.prod_pos fun i _ => factor_pos (hp i))).mp (sub_nonneg.mp finalLog)

end MathFleet.W28.OrderedEuler

open scoped BigOperators

namespace MathFleet.W28.SharpEulerReference

/-- Denominator of the first `k` reference factors, in division-free form. -/
theorem reference_denominator (s k : ℕ) (hs : 1 ≤ s) :
    (s - 1) * (∏ i ∈ Finset.range k, (s ^ (2 ^ i) + 1)) + 1 = s ^ (2 ^ k) := by
  induction k with
  | zero => simpa using Nat.sub_add_cancel hs
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ (2 : ℕ) k, pow_mul, ← Nat.mul_assoc, ← ih]
    ring

/-- Advancing a denominator through a block below the reference preserves its
doubly exponential size bound. No primeness or pairwise coprimality is needed. -/
theorem denominator_block {a d m k : ℕ}
    (hm : m ≤ ∏ i ∈ Finset.range k, ((a * d + 1) ^ (2 ^ i) + 1)) :
    a * (d * m) + 1 ≤ (a * d + 1) ^ (2 ^ k) := by
  calc
    a * (d * m) + 1 = (a * d) * m + 1 := by rw [Nat.mul_assoc]
    _ ≤ (a * d) * (∏ i ∈ Finset.range k, ((a * d + 1) ^ (2 ^ i) + 1)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (a * d) hm) 1
    _ = (a * d + 1) ^ (2 ^ k) := by
      simpa using reference_denominator (a * d + 1) k (by omega)

/-- The product of the reference Euler factors, with its terminal denominator cleared. -/
theorem reference_euler_product (s : ℝ) (hs : 1 < s) (k : ℕ) :
    (∏ i ∈ Finset.range k, s ^ (2 ^ i) / (s ^ (2 ^ i) + 1)) *
        (1 - 1 / s ^ (2 ^ k)) = 1 - 1 / s := by
  have step (u : ℝ) (hu : 0 < u) :
      u / (u + 1) * (1 - 1 / u ^ 2) = 1 - 1 / u := by
    have huv : u + 1 ≠ 0 := by positivity
    field_simp [ne_of_gt hu, huv] <;> ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ (2 : ℕ) k, pow_mul, mul_assoc,
      step _ (pow_pos (by linarith : 0 < s) _), ih]

/-- Integer numerator separation with the *unreduced* denominator.
This applies to products with repeated factors as well as composite factors. -/
theorem integral_gap {a b e d : ℕ} (hb : 0 < b) (hd : 0 < d) (hne : b * e ≠ a * d) :
    1 ≤ |(e : ℝ) / d - (a : ℝ) / b| * ((b : ℝ) * d) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have scaled : ((e : ℝ) / d - (a : ℝ) / b) * ((b : ℝ) * d) =
      (b : ℝ) * e - (a : ℝ) * d := by
    field_simp [ne_of_gt hb', ne_of_gt hd'] <;> ring
  rw [← abs_of_pos (mul_pos hb' hd'), ← abs_mul, scaled]
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (b : ℝ) * e + 1 ≤ (a : ℝ) * d := by
      exact_mod_cast (show b * e + 1 ≤ a * d from h)
    rw [abs_of_nonpos (by linarith : (b : ℝ) * e - (a : ℝ) * d ≤ 0)]
    linarith
  · have hh : (a : ℝ) * d + 1 ≤ (b : ℝ) * e := by
      exact_mod_cast (show a * d + 1 ≤ b * e from h)
    exact le_trans (by linarith : 1 ≤ (b : ℝ) * e - (a : ℝ) * d) (le_abs_self _)

/-- A bounded denominator at a nonattained prefix gives the required absolute gap. -/
theorem gap_at_bounded_denominator {a b e d A : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hne : b * e ≠ a * d)
    (hsize : a * d + 1 ≤ A) :
    ((a : ℝ) / b) / ((A : ℝ) - 1) ≤ |(e : ℝ) / d - (a : ℝ) / b| := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hsize' : (a : ℝ) * d + 1 ≤ A := by exact_mod_cast hsize
  have hA : 0 < (A : ℝ) - 1 := by linarith [mul_pos ha' hd']
  have hgap := integral_gap hb hd hne
  apply (div_le_iff₀ hA).2
  apply (div_le_iff₀ hb').2
  have cleared : (a : ℝ) * d ≤
      (|(e : ℝ) / d - (a : ℝ) / b| * ((A : ℝ) - 1) * (b : ℝ)) * d := by
    calc
      (a : ℝ) * d ≤ (A : ℝ) - 1 := by linarith
      _ ≤ ((A : ℝ) - 1) * (|(e : ℝ) / d - (a : ℝ) / b| * ((b : ℝ) * d)) := by
        simpa using mul_le_mul_of_nonneg_left hgap hA.le
      _ = _ := by ring
  exact le_of_not_gt fun bad => (not_lt_of_ge cleared) (mul_lt_mul_of_pos_right bad hd')

end MathFleet.W28.SharpEulerReference

open scoped BigOperators

namespace MathFleet.W28.SharpEulerRank

def denominator (p : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, p i
def numerator (p : ℕ → ℕ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (p i - 1)

noncomputable def ratio (p : ℕ → ℕ) (k : ℕ) : ℝ :=
  (numerator p k : ℝ) / (denominator p k : ℝ)

private theorem denominator_pos {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) (k : ℕ) :
    0 < denominator p k :=
  Finset.prod_pos fun i _ => by have := hp i; omega

private theorem ratio_eq_product {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) (k : ℕ) :
    ratio p k = ∏ i ∈ Finset.range k, ((p i : ℝ) - 1) / (p i : ℝ) := by
  have hc (i : ℕ) : ((p i - 1 : ℕ) : ℝ) = (p i : ℝ) - 1 := by
    have hi : 1 ≤ p i := by have := hp i; omega
    simp [Nat.cast_sub hi]
  simp [ratio, numerator, denominator, Finset.prod_div_distrib, hc]

private theorem ratio_nonneg (p : ℕ → ℕ) (k : ℕ) : 0 ≤ ratio p k := by
  unfold ratio
  positivity

private theorem ratio_antitone {p : ℕ → ℕ} (hp : ∀ i, 2 ≤ p i) : Antitone (ratio p) := by
  apply antitone_nat_of_succ_le
  intro i
  have hi : 0 < (p i : ℝ) := by exact_mod_cast (show 0 < p i by have := hp i; omega)
  have factor : ((p i : ℝ) - 1) / p i ≤ 1 :=
    (div_le_iff₀ hi).2 (by linarith)
  have hstep : ratio p (i + 1) = ratio p i * (((p i : ℝ) - 1) / p i) := by
    rw [ratio_eq_product hp (i + 1), Finset.prod_range_succ, ratio_eq_product hp i]
  rw [hstep]
  simpa using mul_le_mul_of_nonneg_left factor (ratio_nonneg p i)

private theorem seed_lower {a b e d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : (a : ℝ) / b < (e : ℝ) / d) :
    (a : ℝ) / b ≤ ((e : ℝ) / d) * (1 - 1 / ((a : ℝ) * d + 1)) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcross : (a : ℝ) * d < (e : ℝ) * b := (div_lt_div_iff₀ hb' hd').mp h
  have hnat : a * d < e * b := by exact_mod_cast hcross
  have hint : (a : ℝ) * d + 1 ≤ (e : ℝ) * b := by
    exact_mod_cast (show a * d + 1 ≤ e * b from hnat)
  have hs : 0 < (a : ℝ) * d + 1 := by positivity
  calc
    (a : ℝ) / b ≤ ((a : ℝ) * e) / ((a : ℝ) * d + 1) := by
      apply (div_le_div_iff₀ hb' hs).2
      calc
        _ ≤ (a : ℝ) * ((e : ℝ) * b) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = _ := by ring
    _ = ((e : ℝ) / d) * (1 - 1 / ((a : ℝ) * d + 1)) := by
      field_simp [ne_of_gt hd', ne_of_gt hs] <;> ring

private theorem tail_gap {x y U A : ℝ} (hx : 0 < x) (hu : 1 < U) (hua : U ≤ A)
    (h : x ≤ y * (1 - 1 / U)) : x / (A - 1) ≤ |y - x| := by
  have hu' : 0 < U := by linarith
  have cross : x * U ≤ y * (U - 1) := by
    calc
      _ ≤ (y * (1 - 1 / U)) * U := mul_le_mul_of_nonneg_right h hu'.le
      _ = _ := by field_simp [ne_of_gt hu'] <;> ring
  have hnum : x ≤ (y - x) * (U - 1) := by nlinarith
  have hpos : 0 ≤ y - x := by
    by_contra! hneg
    have := mul_neg_of_neg_of_pos hneg (by linarith : 0 < U - 1)
    linarith
  rw [abs_of_nonneg hpos]
  apply (div_le_iff₀ (by linarith : 0 < A - 1)).2
  exact hnum.trans (mul_le_mul_of_nonneg_left (by linarith : U - 1 ≤ A - 1) hpos)

/-- Rational separation at every finite rank, provided every prefix is unattained.
The ordered integer factors may repeat and need not be prime. -/
theorem sharp_gap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : ℕ → ℕ)
    (hp : ∀ i, 2 ≤ p i) (hsorted : Monotone p) (r : ℕ)
    (hunattained : ∀ j ≤ r, b * numerator p j ≠ a * denominator p j) :
    ((a : ℝ) / b) / ((((a + 1) ^ (2 ^ r) : ℕ) : ℝ) - 1) ≤
      |ratio p r - (a : ℝ) / b| := by
  classical
  let A (i : ℕ) := (a + 1) ^ (2 ^ i)
  have hAadd (i k : ℕ) : A (i + k) = (A i) ^ (2 ^ k) := by
    simp only [A, pow_add (2 : ℕ) i k, pow_mul]
  have hAmono : Monotone A := fun i j hij =>
    Nat.pow_le_pow_right (by omega : 0 < a + 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hij)
  let S := (Finset.range (r + 1)).filter (fun i => a * denominator p i + 1 ≤ A i)
  have hzero : 0 ∈ S := by simp [S, A, denominator]
  have hS : S.Nonempty := ⟨0, hzero⟩
  let j := S.max' hS
  have hjmem : j ∈ S := S.max'_mem hS
  have hj : j ≤ r ∧ a * denominator p j + 1 ≤ A j := by
    simpa [S, Nat.lt_succ_iff] using hjmem
  have maximal {i : ℕ} (hir : i ≤ r) (his : a * denominator p i + 1 ≤ A i) : i ≤ j :=
    S.le_max' i (by simpa [S, Nat.lt_succ_iff] using And.intro hir his)
  have bounded : ((a : ℝ) / b) / ((A r : ℝ) - 1) ≤ |ratio p j - (a : ℝ) / b| :=
    SharpEulerReference.gap_at_bounded_denominator ha hb (denominator_pos hp j)
      (hunattained j hj.1) (hj.2.trans (hAmono hj.1))
  by_cases finalIndex : j = r
  · simpa [finalIndex, A] using bounded
  by_cases low : ratio p j ≤ (a : ℝ) / b
  · have downhill := ratio_antitone hp hj.1
    rw [abs_of_nonpos (sub_nonpos.mpr low)] at bounded
    rw [abs_of_nonpos (sub_nonpos.mpr (downhill.trans low))]
    change ((a : ℝ) / b) / ((A r : ℝ) - 1) ≤ -(ratio p r - (a : ℝ) / b)
    linarith
  have high : (a : ℝ) / b < ratio p j := lt_of_not_ge low
  let m := r - j
  have hr : j + m = r := Nat.add_sub_of_le hj.1
  let s := a * denominator p j + 1
  have hs : 1 < s := by
    have hd := denominator_pos hp j
    dsimp [s]
    have := Nat.mul_pos ha hd
    omega
  have refDom (k : ℕ) (hk : k ≤ m) :
      (∏ i ∈ Finset.range k, (s ^ (2 ^ i) + 1)) ≤
        ∏ i ∈ Finset.range k, p (j + i) := by
    by_cases kz : k = 0
    · simp [kz]
    by_contra! small
    have split : denominator p (j + k) =
        denominator p j * ∏ i ∈ Finset.range k, p (j + i) := Finset.prod_range_add p j k
    have advance : a * denominator p (j + k) + 1 ≤ A (j + k) := by
      rw [split, hAadd]
      exact (SharpEulerReference.denominator_block (a := a) (d := denominator p j)
        (k := k) small.le).trans (Nat.pow_le_pow_left hj.2 _)
    have hback := maximal (i := j + k) (by omega) advance
    omega
  let P (i : ℕ) : ℝ := p (j + i)
  let Q (i : ℕ) : ℝ := (s : ℝ) ^ (2 ^ i) + 1
  have hs' : 1 < (s : ℝ) := by exact_mod_cast hs
  have pgt (i : ℕ) : 1 < P i := by
    dsimp [P]
    exact_mod_cast (show 1 < p (j + i) from hp (j + i))
  have qgt (i : ℕ) : 1 < Q i := by
    have := pow_pos (by linarith : 0 < (s : ℝ)) (2 ^ i)
    dsimp [Q]
    linarith
  have sorted : Monotone P := by
    intro i k hik
    dsimp [P]
    exact_mod_cast hsorted (Nat.add_le_add_left hik j)
  have realDom (k : ℕ) (hk : k ≤ m) :
      (∏ i ∈ Finset.range k, Q i) ≤ ∏ i ∈ Finset.range k, P i := by
    dsimp [P, Q]
    exact_mod_cast refDom k hk
  have comp := OrderedEuler.prefix_product_euler_comparison m P Q pgt qgt sorted realDom
  have compare : (∏ i ∈ Finset.range m, (s : ℝ) ^ (2 ^ i) / ((s : ℝ) ^ (2 ^ i) + 1)) ≤
      ∏ i ∈ Finset.range m, ((P i - 1) / P i) := by simpa [Q] using comp
  have splitReal : ratio p r =
      ratio p j * ∏ i ∈ Finset.range m, ((P i - 1) / P i) := by
    rw [← hr, ratio_eq_product hp (j + m), ratio_eq_product hp j]
    exact Finset.prod_range_add (fun i => ((p i : ℝ) - 1) / p i) j m
  have upperNat : s ^ (2 ^ m) ≤ A r := by
    rw [← hr, hAadd]
    exact Nat.pow_le_pow_left hj.2 _
  have gtNat : 1 < s ^ (2 ^ m) := calc
    1 < s := hs
    _ = s ^ 1 := by simp
    _ ≤ s ^ (2 ^ m) :=
      Nat.pow_le_pow_right (by omega : 0 < s) (by positivity : 0 < (2 : ℕ) ^ m)
  have gtReal : 1 < (s : ℝ) ^ (2 ^ m) := by exact_mod_cast gtNat
  have factor : 0 ≤ 1 - 1 / (s : ℝ) ^ (2 ^ m) := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (lt_trans zero_lt_one gtReal)).2 (by simpa using gtReal.le)
  have xseed : (a : ℝ) / b ≤ ratio p j * (1 - 1 / (s : ℝ)) := by
    simpa [s, ratio] using seed_lower hb (denominator_pos hp j) high
  apply tail_gap (x := (a : ℝ) / b) (U := (s : ℝ) ^ (2 ^ m)) (by positivity) gtReal
    (by exact_mod_cast upperNat)
  calc
    (a : ℝ) / b ≤ ratio p j * (1 - 1 / (s : ℝ)) := xseed
    _ = ratio p j * ((∏ i ∈ Finset.range m, (s : ℝ) ^ (2 ^ i) / ((s : ℝ) ^ (2 ^ i) + 1)) *
        (1 - 1 / (s : ℝ) ^ (2 ^ m))) := by
      rw [SharpEulerReference.reference_euler_product _ hs' m]
    _ ≤ ratio p j * ((∏ i ∈ Finset.range m, ((P i - 1) / P i)) *
        (1 - 1 / (s : ℝ) ^ (2 ^ m))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right compare factor) (ratio_nonneg p j)
    _ = ratio p r * (1 - 1 / (s : ℝ) ^ (2 ^ m)) := by rw [splitReal, mul_assoc]

end MathFleet.W28.SharpEulerRank

namespace MathFleet.W28.TotientRationalRank

open scoped BigOperators
open SharpEulerRank

/-- Every prime occurs only once in the product over the distinct factors of `n`. -/
private theorem squarefree_radical (n : ℕ) :
    Squarefree (∏ q ∈ n.primeFactors, q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).2 hpq)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree

/-- Quantitative separation from any positive reduced rational with nonsquarefree denominator.
The rank is the number of distinct primes of the original integer, including rank zero at 1.
The ordered-product estimate is the sharp rational-gap lemma above. -/
theorem sharp_totient_gap {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hbs : ¬ Squarefree b) :
    ((a : ℝ) / b) / ((((a + 1) ^ (2 ^ n.primeFactors.card) : ℕ) : ℝ) - 1) ≤
      |(n.totient : ℝ) / n - (a : ℝ) / b| := by
  classical
  let r := n.primeFactors.card
  let e : Fin r ↪o ℕ := n.primeFactors.orderEmbOfFin rfl
  have emem (i : Fin r) : e i ∈ n.primeFactors :=
    n.primeFactors.orderEmbOfFin_mem rfl i
  let p (i : ℕ) : ℕ := if hi : i < r then e ⟨i, hi⟩ else n + 2
  have hp (i : ℕ) : 2 ≤ p i := by
    by_cases hi : i < r
    · simpa only [p, dif_pos hi] using
        (Nat.prime_of_mem_primeFactors (emem ⟨i, hi⟩)).two_le
    · simp only [p, dif_neg hi]
      omega
  have hsorted : Monotone p := by
    intro i j hij
    by_cases hi : i < r
    · by_cases hj : j < r
      · simp only [p, dif_pos hi, dif_pos hj]
        exact e.monotone (show (⟨i, hi⟩ : Fin r) ≤ ⟨j, hj⟩ from hij)
      · simp only [p, dif_pos hi, dif_neg hj]
        exact (Nat.le_of_mem_primeFactors (emem ⟨i, hi⟩)).trans (by omega)
    · have hj : ¬ j < r := by omega
      simp only [p, dif_neg hi, dif_neg hj, le_refl]
  have hprod (f : ℕ → ℕ) :
      (∏ i ∈ Finset.range r, f (p i)) = ∏ q ∈ n.primeFactors, f q := by
    calc
      _ = ∏ i : Fin r, f (p i) := Finset.prod_range _
      _ = ∏ i : Fin r, f (e i) := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [p, dif_pos i.isLt]
      _ = ∏ q ∈ Finset.univ.map e.toEmbedding, f q :=
        (Finset.prod_map Finset.univ e.toEmbedding f).symm
      _ = _ := by
        rw [show Finset.univ.map e.toEmbedding = n.primeFactors from
          n.primeFactors.map_orderEmbOfFin_univ rfl]
  have hd : denominator p r = ∏ q ∈ n.primeFactors, q := hprod id
  have he : numerator p r = ∏ q ∈ n.primeFactors, (q - 1) := hprod (fun q => q - 1)
  have hunattained (j : ℕ) (hj : j ≤ r) :
      b * numerator p j ≠ a * denominator p j := by
    intro hit
    have hdiv : b ∣ a * denominator p j := ⟨numerator p j, hit.symm⟩
    have hprefix : denominator p j ∣ denominator p r :=
      Finset.prod_dvd_prod_of_subset _ _ p (Finset.range_mono hj)
    have hrad : b ∣ denominator p r := (hab.symm.dvd_of_dvd_mul_left hdiv).trans hprefix
    rw [hd] at hrad
    exact hbs ((squarefree_radical n).squarefree_of_dvd hrad)
  have hradpos : 0 < ∏ q ∈ n.primeFactors, q :=
    Finset.prod_pos fun q hq => Nat.pos_of_mem_primeFactors hq
  have hratio : ratio p r = (n.totient : ℝ) / n := by
    rw [ratio, he, hd]
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hradpos.ne') (Nat.cast_ne_zero.mpr hn.ne')).2
    exact_mod_cast (show (∏ q ∈ n.primeFactors, (q - 1)) * n =
      n.totient * ∏ q ∈ n.primeFactors, q from
        (Nat.mul_comm _ _).trans (Nat.totient_mul_prod_primeFactors n).symm)
  simpa only [hratio] using sharp_gap ha hb p hp hsorted r hunattained

end MathFleet.W28.TotientRationalRank
