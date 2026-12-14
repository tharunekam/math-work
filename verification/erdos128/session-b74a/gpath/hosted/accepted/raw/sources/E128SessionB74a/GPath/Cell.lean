import E128SessionB74a.GPath.Action
import E128SessionB74a.GPath.Quadratic
import E128SessionB74a.GPath.Weighted

/-!
# Real soundness of the original GPath cell checker

Session sess-20261214-0559-b74a. Generic support for the original Grötzsch
donor; this does not assert a complete cover or a registered endpoint.
The original GPathKernel remains unchanged.
-/

set_option autoImplicit false

noncomputable section

namespace E128SessionB74a.GPath

open scoped BigOperators
open GPathKernel

def Good (w : W) : Prop :=
  ∃ h : W, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧
    mass h = mass w / 2 ∧ Extreme w h ∧ energy h ≤ (mass w) ^ 2 / 25

theorem twiceEnergy_eval (a : Action) (w : W) :
    evalQuad (twiceEnergy a) w = 2 * energy (takeHalf a w) := by
  rw [evalQuad_twiceEnergy]
  have h0 : evalForm (taken a 0) w = 2 * takeHalf a w (0 : Fin 11) :=
    taken_eval a w (0 : Fin 11)
  have h1 : evalForm (taken a 1) w = 2 * takeHalf a w (1 : Fin 11) :=
    taken_eval a w (1 : Fin 11)
  have h2 : evalForm (taken a 2) w = 2 * takeHalf a w (2 : Fin 11) :=
    taken_eval a w (2 : Fin 11)
  have h3 : evalForm (taken a 3) w = 2 * takeHalf a w (3 : Fin 11) :=
    taken_eval a w (3 : Fin 11)
  have h4 : evalForm (taken a 4) w = 2 * takeHalf a w (4 : Fin 11) :=
    taken_eval a w (4 : Fin 11)
  have h5 : evalForm (taken a 5) w = 2 * takeHalf a w (5 : Fin 11) :=
    taken_eval a w (5 : Fin 11)
  have h6 : evalForm (taken a 6) w = 2 * takeHalf a w (6 : Fin 11) :=
    taken_eval a w (6 : Fin 11)
  have h7 : evalForm (taken a 7) w = 2 * takeHalf a w (7 : Fin 11) :=
    taken_eval a w (7 : Fin 11)
  have h8 : evalForm (taken a 8) w = 2 * takeHalf a w (8 : Fin 11) :=
    taken_eval a w (8 : Fin 11)
  have h9 : evalForm (taken a 9) w = 2 * takeHalf a w (9 : Fin 11) :=
    taken_eval a w (9 : Fin 11)
  have h10 : evalForm (taken a 10) w = 2 * takeHalf a w (10 : Fin 11) :=
    taken_eval a w (10 : Fin 11)
  simp only [edges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hprod (x y : ℝ) : (2 * x) * (2 * y) = 2 * (2 * (x * y)) := by
    ring
  unfold energy
  simp only [hprod, mul_add, add_zero, add_assoc]

theorem cell_fields (rows : List Row) (c : Cell)
    (hc : check rows c = true) :
    0 < c.scale ∧ (c.actions.map Action.weight).sum = c.scale ∧
      (∀ t ∈ c.products, t.1 ≤ t.2.1 ∧ t.2.1 < rows.length) ∧
      (∀ a ∈ c.actions, checkAction rows a = true) ∧
      (∀ i j : Fin 11, i ≤ j → checkCoeff rows c i.val j.val = true) := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, vertices, List.mem_range, and_assoc] at hc
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, ?_⟩
  intro i j hij
  have hnat : i.val ≤ j.val := hij
  exact (hc.2.2.2.2 i.val i.isLt j.val j.isLt).resolve_left
    (not_lt_of_ge hnat)

theorem checked_cell_energy_bound (rows : List Row) (c : Cell) (w : W)
    (hc : check rows c = true) (hw : ∀ i, 0 ≤ w i)
    (hr : RowsHold rows w) :
    (c.actions.map (fun a => (a.weight : ℝ) * energy (takeHalf a w))).sum ≤
      (c.scale : ℝ) * ((mass w) ^ 2 / 25) := by
  obtain ⟨_hscale, _hsum, hprod, _hact, hcoeff⟩ := cell_fields rows c hc
  let E : ℕ → ℕ → ℤ := fun i j =>
    (c.actions.map (fun a => (a.weight : ℤ) * twiceEnergy a i j)).sum
  let P : ℕ → ℕ → ℤ := fun i j =>
    (c.products.map (fun t => (t.2.2 : ℤ) *
      pairCoeff (entry rows t.1) (entry rows t.2.1) i j)).sum
  have hpoly :
      evalQuad (fun i j => 25 * (E i j + P i j)) w ≤
        evalQuad (fun i j => (2 * (c.scale : ℤ)) *
          (if i = j then 1 else 2)) w := by
    apply evalQuad_mono _ _ w hw
    intro i j hij
    have hcij := hcoeff i j hij
    simpa only [checkCoeff, decide_eq_true_eq, E, P] using hcij
  rw [evalQuad_smul, evalQuad_add, evalQuad_scaled_mass_sq] at hpoly
  have hpoly' : (25 : ℝ) * (evalQuad E w + evalQuad P w) ≤
      2 * (c.scale : ℝ) * (mass w) ^ 2 := by
    simpa [mass] using hpoly
  have hE : evalQuad E w =
      2 * (c.actions.map (fun a =>
        (a.weight : ℝ) * energy (takeHalf a w))).sum := by
    dsimp only [E]
    rw [evalQuad_weighted_nat_list_sum]
    simp only [twiceEnergy_eval]
    induction c.actions with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      ring
  have hP : 0 ≤ evalQuad P w := by
    dsimp only [P]
    rw [evalQuad_weighted_nat_list_sum]
    apply sum_map_nonneg
    intro t ht
    obtain ⟨hle, hlt⟩ := hprod t ht
    have hleft := entry_nonneg rows w hr t.1 (lt_of_le_of_lt hle hlt)
    have hright := entry_nonneg rows w hr t.2.1 hlt
    exact mul_nonneg (Nat.cast_nonneg t.2.2)
      (evalQuad_pairCoeff_nonneg _ _ w hleft hright)
  rw [hE] at hpoly'
  nlinarith only [hpoly', hP]

theorem checked_cell_sound (rows : List Row) (c : Cell) (w : W)
    (hc : check rows c = true) (hw : ∀ i, 0 ≤ w i)
    (hr : RowsHold rows w) : Good w := by
  obtain ⟨hscale, hsum, _hprod, hact, _hcoeff⟩ := cell_fields rows c hc
  have hweights : ∀ a ∈ c.actions, 0 < a.weight := by
    intro a ha
    exact (action_fields rows a (hact a ha)).2.1
  obtain ⟨a, ha, henergy⟩ := positive_weighted_choice c.actions Action.weight
    (fun a => energy (takeHalf a w)) c.scale ((mass w) ^ 2 / 25)
    hscale hsum hweights (checked_cell_energy_bound rows c w hc hw hr)
  obtain ⟨hcapacity, hmass, hextreme⟩ :=
    checked_action_sound rows a w (hact a ha) hw hr
  exact ⟨takeHalf a w, hcapacity, hmass, hextreme, henergy⟩

end E128SessionB74a.GPath
