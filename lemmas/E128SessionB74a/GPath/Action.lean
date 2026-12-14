import E128SessionB74a.GPath.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real semantics of the original GPath actions

Session sess-20261214-0559-b74a. This is generic support for the original
Grötzsch donor owner, not a new certificate or registered endpoint.
The masks, capacity checks and twice-coordinate convention are those of
W9061605's GPathKernel at f3cf526450479c738223ebe74b4e9262641d5741.
Preserve W9061605/W9061604/W160/W17 and the original graph/certificate authors.
-/

set_option autoImplicit false
noncomputable section
namespace E128SessionB74a.GPath
open scoped BigOperators
open GPathKernel

def mass (w : W) : ℝ := ∑ i, w i

def energy (w : W) : ℝ :=
  2 * (w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 0 * w 4 +
    w 1 * w 5 + w 4 * w 5 + w 0 * w 6 + w 2 * w 6 + w 1 * w 7 +
    w 3 * w 7 + w 2 * w 8 + w 4 * w 8 + w 0 * w 9 + w 3 * w 9 +
    w 5 * w 10 + w 6 * w 10 + w 7 * w 10 + w 8 * w 10 + w 9 * w 10)

def Extreme (w h : W) : Prop :=
  ∃ p : Fin 11, ∀ i, i ≠ p → h i = 0 ∨ h i = w i

def selectedMass (a : Action) (w : W) : ℝ := evalForm (bit a.mask) w

def takeHalf (a : Action) (w : W) (i : Fin 11) : ℝ :=
  if i.val = a.pivot then mass w / 2 - selectedMass a w
  else if a.mask.testBit i.val then w i else 0

theorem evalForm_one_const (w : W) : evalForm (fun _ => 1) w = mass w := by
  simp [evalForm, mass]

theorem selectedMass_eq_sum (a : Action) (w : W) :
    selectedMass a w = ∑ i : Fin 11, if a.mask.testBit i.val then w i else 0 := by
  simp [selectedMass, evalForm, bit, ite_mul]

theorem lower_eval (a : Action) (w : W) :
    evalForm (fun i => 1 - 2 * bit a.mask i) w =
      mass w - 2 * selectedMass a w := by
  rw [evalForm_sub, evalForm_smul, evalForm_one_const]
  norm_num [selectedMass]

theorem upper_eval (a : Action) (p : Fin 11) (hp : p.val = a.pivot) (w : W) :
    evalForm (fun i => 2 * bit a.mask i + 2 * one a.pivot i - 1) w =
      2 * selectedMass a w + 2 * w p - mass w := by
  rw [evalForm_sub, evalForm_add, evalForm_smul, evalForm_smul,
    evalForm_one_const, ← hp, evalForm_one]
  norm_num [selectedMass]

theorem action_fields (rows : List Row) (a : Action)
    (hc : checkAction rows a = true) :
    a.pivot < 11 ∧ 0 < a.weight ∧ a.mask.testBit a.pivot = false ∧
      checkCap rows a.lower (fun i => 1 - 2 * bit a.mask i) = true ∧
      checkCap rows a.upper (fun i => 2 * bit a.mask i + 2 * one a.pivot i - 1) = true := by
  simp only [checkAction, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at hc
  have hout : a.mask.testBit a.pivot = false := by
    cases hbit : a.mask.testBit a.pivot <;> simp_all
  exact ⟨hc.2.1, hc.2.2.1, hout, hc.2.2.2.2.1, hc.2.2.2.2.2⟩

theorem takeHalf_mass (a : Action) (w : W) (hp : a.pivot < 11)
    (hout : a.mask.testBit a.pivot = false) :
    mass (takeHalf a w) = mass w / 2 := by
  classical
  let p : Fin 11 := ⟨a.pivot, hp⟩
  have hi (i : Fin 11) :
      takeHalf a w i =
        (if a.mask.testBit i.val then w i else 0) +
        (if i = p then mass w / 2 - selectedMass a w else 0) := by
    by_cases h : i = p
    · subst i
      simp [takeHalf, p, hout]
    · have hv : i.val ≠ a.pivot := by
        intro he
        exact h (Fin.ext he)
      simp [takeHalf, hv, h]
  unfold mass
  simp_rw [hi]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← selectedMass_eq_sum]
  simp only [mass]
  linarith

theorem takeHalf_extreme (a : Action) (w : W) (hp : a.pivot < 11) :
    Extreme w (takeHalf a w) := by
  refine ⟨⟨a.pivot, hp⟩, ?_⟩
  intro i hi
  have hv : i.val ≠ a.pivot := by
    intro he
    exact hi (Fin.ext he)
  cases hm : a.mask.testBit i.val <;> simp [takeHalf, hv, hm]

theorem takeHalf_capacity (rows : List Row) (a : Action) (w : W)
    (hc : checkAction rows a = true) (hw : ∀ i, 0 ≤ w i)
    (hr : RowsHold rows w) :
    ∀ i, 0 ≤ takeHalf a w i ∧ takeHalf a w i ≤ w i := by
  obtain ⟨hp, _hweight, _hout, hl, hu⟩ := action_fields rows a hc
  let p : Fin 11 := ⟨a.pivot, hp⟩
  have hlow := checked_capacity_sound rows a.lower
    (fun i => 1 - 2 * bit a.mask i) w hl hw hr
  have hupp := checked_capacity_sound rows a.upper
    (fun i => 2 * bit a.mask i + 2 * one a.pivot i - 1) w hu hw hr
  rw [lower_eval] at hlow
  rw [upper_eval a p rfl w] at hupp
  intro i
  by_cases hi : i = p
  · subst i
    simp only [takeHalf, p, ite_true]
    constructor <;> linarith
  · have hv : i.val ≠ a.pivot := by
      intro he
      exact hi (Fin.ext he)
    cases hm : a.mask.testBit i.val <;> simp [takeHalf, hv, hm, hw i]

theorem taken_eval (a : Action) (w : W) (i : Fin 11) :
    evalForm (taken a i.val) w = 2 * takeHalf a w i := by
  by_cases hi : i.val = a.pivot
  · have ht : (taken a i.val) = (fun j => 1 - 2 * bit a.mask j) := by
      funext j
      simp [taken, hi]
    rw [ht, lower_eval]
    simp only [takeHalf, hi, ite_true]
    ring
  · have ht : (taken a i.val) =
        (fun j => (2 * bit a.mask i.val) * one i.val j) := by
      funext j
      simp [taken, hi]
    rw [ht, evalForm_smul, evalForm_one]
    cases hm : a.mask.testBit i.val <;> simp [takeHalf, hi, bit, hm]

theorem checked_action_sound (rows : List Row) (a : Action) (w : W)
    (hc : checkAction rows a = true) (hw : ∀ i, 0 ≤ w i)
    (hr : RowsHold rows w) :
    (∀ i, 0 ≤ takeHalf a w i ∧ takeHalf a w i ≤ w i) ∧
      mass (takeHalf a w) = mass w / 2 ∧ Extreme w (takeHalf a w) := by
  obtain ⟨hp, _hweight, hout, _hl, _hu⟩ := action_fields rows a hc
  exact ⟨takeHalf_capacity rows a w hc hw hr,
    takeHalf_mass a w hp hout, takeHalf_extreme a w hp⟩

end E128SessionB74a.GPath
