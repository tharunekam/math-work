import Interpolation

/- Session sess-20261211-2255-82f0. Conditional support adapter only.
The donor statement/graph/energy follow the immutable W9061605 GPath emitter
f3cf526450479c738223ebe74b4e9262641d5741; all fourteen maps follow W160.
W9061604 certificate/search, W160 fiber lift, W17 rounding, and the original
@AmfixXx/@sanchan Vega graph credits are preserved. No donor certificate or
registered sixteen-vertex theorem is asserted by this conditional module. -/

set_option autoImplicit false
noncomputable section

namespace E128Session82f0.GPathSupport
open scoped BigOperators

abbrev X := Fin 11
abbrev W := X → ℝ

def mass (w : W) : ℝ := w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10

def energy (w : W) : ℝ := 2 * ((w 0) * (w 1) + (w 1) * (w 2) + (w 2) * (w 3) + (w 3) * (w 4) + (w 0) * (w 4) + (w 1) * (w 5) + (w 4) * (w 5) + (w 0) * (w 6) + (w 2) * (w 6) + (w 1) * (w 7) + (w 3) * (w 7) + (w 2) * (w 8) + (w 4) * (w 8) + (w 0) * (w 9) + (w 3) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10) + (w 7) * (w 10) + (w 8) * (w 10) + (w 9) * (w 10))

def Extreme (w h : W) : Prop :=
  ∃ p : X, ∀ i, i ≠ p → h i = 0 ∨ h i = w i

/-- Exactly the original normalized endpoint, including Extreme and all sixteen bounds. -/
def Endpoint : Prop :=
  ∀ (w : W), (∀ i, 0 ≤ w i) → mass w = 1 →
    w 0 + w 2 + w 5 + w 7 ≤ 2/5 →
    w 0 + w 3 + w 5 + w 8 ≤ 2/5 →
    w 1 + w 3 + w 6 + w 8 ≤ 2/5 →
    w 3 + w 5 + w 6 + w 8 ≤ 2/5 →
    w 0 + w 5 + w 7 + w 8 ≤ 2/5 →
    w 1 + w 4 + w 6 + w 9 ≤ 2/5 →
    w 2 + w 4 + w 7 + w 9 ≤ 2/5 →
    w 2 + w 5 + w 7 + w 9 ≤ 2/5 →
    w 4 + w 6 + w 7 + w 9 ≤ 2/5 →
    w 1 + w 6 + w 8 + w 9 ≤ 2/5 →
    w 5 + w 6 + w 7 + w 8 + w 9 ≤ 2/5 →
    w 0 + w 2 + w 10 ≤ 2/5 →
    w 0 + w 3 + w 10 ≤ 2/5 →
    w 1 + w 3 + w 10 ≤ 2/5 →
    w 1 + w 4 + w 10 ≤ 2/5 →
    w 2 + w 4 + w 10 ≤ 2/5 →
    1/2 ≤ w 0 + w 1 + w 7 + w 9 →
    ∃ h : W, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧
      mass h = 1/2 ∧ Extreme w h ∧ energy h ≤ 1/25

private def neighbors : Array Nat := #[594, 165, 330, 660, 297, 1042, 1029, 1034, 1044, 1033, 992]

def rel (i j : X) : Prop := (neighbors[i.val]!).testBit j.val = true

instance : DecidableRel rel := fun i j =>
  inferInstanceAs (Decidable ((neighbors[i.val]!).testBit j.val = true))

private def masks : Array Nat := #[165, 297, 330, 360, 417, 594, 660, 676, 720, 834, 992, 1029, 1033, 1034, 1042, 1044]

def independentMask (r : Fin 16) (i : X) : Bool := (masks[r.val]!).testBit i.val

def selected (i : X) : Bool := (643 : Nat).testBit i.val

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem independentMask_independent : ∀ (r : Fin 16) (i j : X),
    independentMask r i = true → independentMask r j = true → ¬ rel i j := by
  decide +kernel

theorem mass_eq_sum (w : W) : mass w = ∑ i, w i := by
  norm_num [mass, Fin.sum_univ_succ, Fin.succ] ; ring1!

theorem selected_sum (w : W) :
    (∑ i, if selected i then w i else 0) = w 0 + w 1 + w 7 + w 9 := by
  norm_num [selected, Fin.sum_univ_succ, Fin.succ, Nat.testBit_eq_decide_div_mod_eq] ; ring1!

theorem edge_eq_energy (w : W) :
    W160Interpolation.edge rel w w = energy w := by
  norm_num [W160Interpolation.edge, rel, neighbors, energy, Fin.sum_univ_succ,
    Fin.succ, Nat.testBit_eq_decide_div_mod_eq] ; ring1!

theorem endpoint_half (target : Endpoint) (w : W)
    (hw : ∀ i, 0 ≤ w i) (hm : (∑ i, w i) = 1)
    (hind : ∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬ rel i j) →
      (∑ i, if a i then w i else 0) ≤ 2/5)
    (hh : 1/2 ≤ ∑ i, if selected i then w i else 0) :
    ∃ t : W, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = 1/2 ∧
      W160Interpolation.edge rel t t ≤ 1/25 := by
  have hm' : mass w = 1 := (mass_eq_sum w).trans hm
  have hh' : 1/2 ≤ w 0 + w 1 + w 7 + w 9 := by
    simpa only [selected_sum] using hh
  obtain ⟨t, ht, hmass, _hextreme, he⟩ := target w hw hm'
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 0) (independentMask_independent 0))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 1) (independentMask_independent 1))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 2) (independentMask_independent 2))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 3) (independentMask_independent 3))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 4) (independentMask_independent 4))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 5) (independentMask_independent 5))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 6) (independentMask_independent 6))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 7) (independentMask_independent 7))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 8) (independentMask_independent 8))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 9) (independentMask_independent 9))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 10) (independentMask_independent 10))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 11) (independentMask_independent 11))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 12) (independentMask_independent 12))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 13) (independentMask_independent 13))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 14) (independentMask_independent 14))
    (by simpa [independentMask, masks, Fin.sum_univ_succ, Fin.succ,
        Nat.testBit_eq_decide_div_mod_eq, add_assoc] using
      hind (independentMask 15) (independentMask_independent 15))
    hh'
  exact ⟨t, ht, (mass_eq_sum t).symm.trans hmass, (edge_eq_energy t).le.trans he⟩

end E128Session82f0.GPathSupport
