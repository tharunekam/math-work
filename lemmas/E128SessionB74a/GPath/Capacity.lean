import GPathKernel
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Real soundness of the original GPath capacity certificates

Session sess-20261214-0559-b74a.
This module interprets the unchanged GPathKernel integer checker supplied by
W9061605. The original W9061604 certificate/search, W160 transport, W17
rounding, and graph-author attribution are preserved. No concrete donor
certificate, registered target, or publication result is asserted here.
-/

set_option autoImplicit false

noncomputable section

namespace E128SessionB74a.GPath

open scoped BigOperators

abbrev W := Fin 11 → ℝ

/-- Evaluate an integer coefficient form at the eleven real coordinates. -/
def evalForm (f : ℕ → ℤ) (w : W) : ℝ :=
  ∑ i : Fin 11, (f i.val : ℝ) * w i

/-- Missing row entries have the same zero default as the original checker. -/
def evalRow (r : GPathKernel.Row) (w : W) : ℝ :=
  evalForm (fun i => r.getD i 0) w

/-- Every stored integer row defines a nonnegative real form. -/
def RowsHold (rows : List GPathKernel.Row) (w : W) : Prop :=
  ∀ r ∈ rows, 0 ≤ evalRow r w

theorem evalForm_congr (f g : ℕ → ℤ) (w : W)
    (hfg : ∀ i : Fin 11, f i.val = g i.val) :
    evalForm f w = evalForm g w := by
  unfold evalForm
  exact Finset.sum_congr rfl (fun i _ => by rw [hfg i])

theorem evalForm_zero (w : W) : evalForm (fun _ => 0) w = 0 := by
  simp [evalForm]

theorem evalForm_add (f g : ℕ → ℤ) (w : W) :
    evalForm (fun i => f i + g i) w = evalForm f w + evalForm g w := by
  simp only [evalForm, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem evalForm_sub (f g : ℕ → ℤ) (w : W) :
    evalForm (fun i => f i - g i) w = evalForm f w - evalForm g w := by
  simp only [evalForm, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem evalForm_neg (f : ℕ → ℤ) (w : W) :
    evalForm (fun i => -f i) w = -evalForm f w := by
  simp only [evalForm, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

theorem evalForm_smul (a : ℤ) (f : ℕ → ℤ) (w : W) :
    evalForm (fun i => a * f i) w = (a : ℝ) * evalForm f w := by
  simp only [evalForm, Int.cast_mul, mul_assoc, Finset.mul_sum]

theorem evalForm_const (a : ℤ) (w : W) :
    evalForm (fun _ => a) w = (a : ℝ) * ∑ i : Fin 11, w i := by
  simp only [evalForm, Finset.mul_sum]

theorem evalForm_one (p : Fin 11) (w : W) :
    evalForm (GPathKernel.one p.val) w = w p := by
  calc
    evalForm (GPathKernel.one p.val) w =
        ∑ i : Fin 11, if i = p then w p else 0 := by
      unfold evalForm
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = p
      · subst i
        simp [GPathKernel.one]
      · have hp : p.val ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [GPathKernel.one, hi, hp]
    _ = w p := by simp

theorem evalForm_list_sum {α : Type*} (l : List α) (f : α → ℕ → ℤ) (w : W) :
    evalForm (fun i => (l.map (fun a => f a i)).sum) w =
      (l.map (fun a => evalForm (f a) w)).sum := by
  induction l with
  | nil => simp [evalForm]
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [evalForm_add, ih]

theorem evalForm_mono (f g : ℕ → ℤ) (w : W)
    (hw : ∀ i, 0 ≤ w i) (hfg : ∀ i : Fin 11, f i.val ≤ g i.val) :
    evalForm f w ≤ evalForm g w := by
  unfold evalForm
  apply Finset.sum_le_sum
  intro i _
  have hcast : (f i.val : ℝ) ≤ (g i.val : ℝ) := by
    exact Int.cast_le.mpr (hfg i)
  exact mul_le_mul_of_nonneg_right hcast (hw i)

/-- Negating a row commutes with its zero-default evaluation, at every length. -/
theorem evalRow_map_neg (r : GPathKernel.Row) (w : W) :
    evalRow (r.map Int.neg) w = -evalRow r w := by
  change evalForm (fun i => (r.map Int.neg).getD i 0) w =
    -evalForm (fun i => r.getD i 0) w
  rw [← evalForm_neg]
  apply evalForm_congr
  intro i
  simp only [List.getD, List.getElem?_map]
  cases r[i.val]? <;> rfl

theorem rowsHold_append (left right : List GPathKernel.Row) (w : W) :
    RowsHold (left ++ right) w ↔ RowsHold left w ∧ RowsHold right w := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append.mpr (Or.inl hr)),
      fun r hr => h r (List.mem_append.mpr (Or.inr hr))⟩
  · rintro ⟨hl, hr⟩ r h
    rcases List.mem_append.mp h with h | h
    · exact hl r h
    · exact hr r h

theorem rowsHold_append_singleton (rows : List GPathKernel.Row)
    (r : GPathKernel.Row) (w : W) (hr : RowsHold rows w)
    (hrow : 0 ≤ evalRow r w) : RowsHold (rows ++ [r]) w := by
  apply (rowsHold_append rows [r] w).2
  refine ⟨hr, ?_⟩
  intro s hs
  rcases List.mem_singleton.mp hs with rfl
  exact hrow

theorem evalForm_entry (rows : List GPathKernel.Row) (r : ℕ) (w : W) :
    evalForm (GPathKernel.entry rows r) w = evalRow (rows[r]!) w := rfl

theorem entry_nonneg (rows : List GPathKernel.Row) (w : W)
    (hr : RowsHold rows w) (r : ℕ) (hin : r < rows.length) :
    0 ≤ evalForm (GPathKernel.entry rows r) w := by
  rw [evalForm_entry, getElem!_pos rows r hin]
  exact hr (rows[r]) (List.getElem_mem hin)

/-- A list sum is nonnegative if each listed summand is nonnegative. -/
theorem sum_map_nonneg {α : Type*} (l : List α) (f : α → ℝ) :
    (∀ a ∈ l, 0 ≤ f a) → 0 ≤ (l.map f).sum := by
  induction l with
  | nil =>
      intro _
      simp
  | cons a l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons]
      apply add_nonneg (h a (by simp))
      exact ih (fun b hb => h b (by simp [hb]))

/-- The unchanged Boolean capacity certificate proves its target real form. -/
theorem checked_capacity_sound (rows : List GPathKernel.Row)
    (c : GPathKernel.Capacity) (target : ℕ → ℤ) (w : W)
    (hc : GPathKernel.checkCap rows c target = true)
    (hw : ∀ i, 0 ≤ w i) (hr : RowsHold rows w) :
    0 ≤ evalForm target w := by
  have conditions :
      0 < c.scale ∧
      (∀ t ∈ c.terms, t.1 < rows.length) ∧
      ∀ i ∈ GPathKernel.vertices,
        (c.terms.map (fun t => (t.2 : ℤ) * GPathKernel.entry rows t.1 i)).sum ≤
          (c.scale : ℤ) * target i := by
    simpa only [GPathKernel.checkCap, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, and_assoc] using hc
  rcases conditions with ⟨hscale, hindices, hcoefficients⟩
  let weighted : ℕ → ℤ :=
    fun i => (c.terms.map (fun t => (t.2 : ℤ) * GPathKernel.entry rows t.1 i)).sum
  have hweighted : 0 ≤ evalForm weighted w := by
    change 0 ≤ evalForm
      (fun i => (c.terms.map (fun t => (t.2 : ℤ) * GPathKernel.entry rows t.1 i)).sum) w
    rw [evalForm_list_sum]
    apply sum_map_nonneg
    intro t ht
    rw [evalForm_smul]
    have hweight : (0 : ℝ) ≤ ((t.2 : ℤ) : ℝ) := by
      simpa only [Int.cast_natCast] using (Nat.cast_nonneg t.2 : (0 : ℝ) ≤ (t.2 : ℝ))
    exact mul_nonneg hweight (entry_nonneg rows w hr t.1 (hindices t ht))
  have hbound : evalForm weighted w ≤ evalForm (fun i => (c.scale : ℤ) * target i) w := by
    apply evalForm_mono weighted (fun i => (c.scale : ℤ) * target i) w hw
    intro i
    exact hcoefficients i.val (by simpa only [GPathKernel.vertices, List.mem_range] using i.isLt)
  have hproduct : 0 ≤ (c.scale : ℝ) * evalForm target w := by
    have h := hweighted.trans hbound
    rw [evalForm_smul] at h
    simpa only [Int.cast_natCast] using h
  have hscale_real : (0 : ℝ) < (c.scale : ℝ) := Nat.cast_pos.mpr hscale
  exact (mul_nonneg_iff_of_pos_left hscale_real).mp hproduct

end E128SessionB74a.GPath
