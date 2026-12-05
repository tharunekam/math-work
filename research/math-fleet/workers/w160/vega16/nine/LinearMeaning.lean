import Mathlib

/-! Decode signed row vectors and checked inverse matrices at a routed simplex. -/
namespace W160LinearMeaning
open scoped BigOperators
open W160NinePacket W160NineMeaning W160Subdivision

def coeff (word x : ℕ) : ℤ := (((word >>> (6*x)) % 64 : ℕ) : ℤ) - 32
noncomputable def eval (word : ℕ) (w : V → ℝ) : ℝ :=
  ∑ x : V, (coeff word x.val : ℝ) * w x

def raw9 (f : ℕ → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8
theorem raw9_sum (f : ℕ → ℤ) : raw9 f = ∑ x : V, f x.val := by
  simp [raw9, Fin.sum_univ_succ, add_assoc]

def matrixOK (caps signs mult : Array ℕ) (den : ℕ) : Bool :=
  decide (0 < den) && (List.range 9).all (fun i =>
    decide (at9 (digit caps[i]!) = 480) && decide (0 < mult[i]!)) &&
    (List.range 9).all (fun x => (List.range 9).all (fun y =>
      decide (raw9 (fun i => (digit caps[i]! x : ℤ) * (mult[i]! : ℤ) * coeff signs[i]! y) =
        if x = y then (480 : ℤ) * (den : ℤ) else 0)))

theorem reconstruct (caps signs mult : Array ℕ) (den : ℕ) (w : V → ℝ)
    (h : matrixOK caps signs mult den = true) (hm : (∑ x, w x) = 1)
    (hfacets : ∀ i : V, 0 ≤ eval signs[i.val]! w) : Covers (mass caps) w := by
  simp only [matrixOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  let facet (i x : V) : ℝ := (mult[i.val]! : ℝ) * coeff signs[i.val]! x.val / den
  have hd : (0 : ℝ) < den := by exact_mod_cast h.1.1
  have hv (i : V) : (∑ x, mass caps i x) = 1 := by
    have hi : (∑ x : V, (digit caps[i.val]! x.val : ℝ)) = 480 := by
      exact_mod_cast (at9_sum _).symm.trans (h.1.2 i.val i.isLt).1
    simp only [mass, div_eq_mul_inv, ← Finset.sum_mul, hi]
    norm_num
  apply W160Router.reconstruct (mass caps) facet w hv hm
  · intro i
    change 0 ≤ ∑ x : V, ((mult[i.val]! : ℝ) * coeff signs[i.val]! x.val / den) * w x
    have he : (∑ x : V, ((mult[i.val]! : ℝ) * coeff signs[i.val]! x.val / den) * w x) =
        ((mult[i.val]! : ℝ) / den) * eval signs[i.val]! w := by
      simp only [eval, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [he]
    exact mul_nonneg (by positivity) (hfacets i)
  · intro x y
    have hc := h.2 x.val x.isLt y.val y.isLt
    rw [raw9_sum] at hc
    have eqn : (∑ i : V, (digit caps[i.val]! x.val : ℝ) * (mult[i.val]! : ℝ) *
        (coeff signs[i.val]! y.val : ℝ)) = if x.val = y.val then (480 : ℝ) * den else 0 := by
      by_cases hxy : x = y
      · subst y
        have diag : (∑ i : V, (digit caps[i.val]! x.val : ℤ) * (mult[i.val]! : ℤ) *
            coeff signs[i.val]! x.val) = (480 : ℤ) * den := by simpa using hc
        have realDiag : (∑ i : V, (digit caps[i.val]! x.val : ℝ) * (mult[i.val]! : ℝ) *
            (coeff signs[i.val]! x.val : ℝ)) = (480 : ℝ) * den := by exact_mod_cast diag
        simpa using realDiag
      · have hne : x.val ≠ y.val := fun he => hxy (Fin.ext he)
        have off : (∑ i : V, (digit caps[i.val]! x.val : ℤ) * (mult[i.val]! : ℤ) *
            coeff signs[i.val]! y.val) = 0 := by simpa [hne] using hc
        have realOff : (∑ i : V, (digit caps[i.val]! x.val : ℝ) * (mult[i.val]! : ℝ) *
            (coeff signs[i.val]! y.val : ℝ)) = 0 := by exact_mod_cast off
        simpa [hne] using realOff
    have hr : (∑ i : V, mass caps i x * facet i y) =
        (∑ i : V, (digit caps[i.val]! x.val : ℝ) * (mult[i.val]! : ℝ) *
        (coeff signs[i.val]! y.val : ℝ)) / (480 * den) := by
      simp only [mass, facet, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      field_simp <;> ring
    rw [hr, eqn]
    by_cases hxy : x = y
    · subst y
      simp [ne_of_gt hd]
    · have hval : x.val ≠ y.val := fun he => hxy (Fin.ext he)
      simp [hval,hxy]

def conic : List (ℕ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | p :: rest, x => (p.1 : ℤ) * coeff p.2 x + conic rest x

def implicationOK (den target : ℕ) (terms : List (ℕ × ℕ)) : Bool :=
  decide (0 < den) && (List.range 9).all (fun x =>
    decide ((den : ℤ) * coeff target x = conic terms x))

theorem conic_nonneg (terms : List (ℕ × ℕ)) (w : V → ℝ)
    (h : ∀ p ∈ terms, 0 ≤ eval p.2 w) : 0 ≤ ∑ x : V, (conic terms x.val : ℝ) * w x := by
  induction terms with
  | nil => simp [conic]
  | cons p rest ih =>
    have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (List.mem_cons_self)
    calc
      0 ≤ (p.1 : ℝ) * eval p.2 w + ∑ x : V, (conic rest x.val : ℝ) * w x :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hr
      _ = _ := by
        simp only [eval, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        simp [conic]
        ring

theorem implication (den target : ℕ) (terms : List (ℕ × ℕ)) (w : V → ℝ)
    (hc : implicationOK den target terms = true)
    (hterms : ∀ p ∈ terms, 0 ≤ eval p.2 w) : 0 ≤ eval target w := by
  simp only [implicationOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  have hd : (0 : ℝ) < den := by exact_mod_cast hc.1
  have hscale (x : V) : (den : ℝ) * (coeff target x.val : ℝ) = (conic terms x.val : ℝ) := by
    exact_mod_cast hc.2 x.val x.isLt
  have ht : (den : ℝ) * eval target w = ∑ x : V, (conic terms x.val : ℝ) * w x := by
    simp only [eval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hscale]
    ring
  have h := conic_nonneg terms w hterms
  rw [← ht] at h
  by_contra! hn
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hd hn)

def oppositeOK (a b : ℕ) : Bool := (List.range 9).all (fun x => decide (coeff b x = -coeff a x))

theorem opposite (a b : ℕ) (w : V → ℝ) (h : oppositeOK a b = true) : eval b w = -eval a w := by
  simp only [oppositeOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  unfold eval
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [h x.val x.isLt]
  push_cast
  ring

end W160LinearMeaning
