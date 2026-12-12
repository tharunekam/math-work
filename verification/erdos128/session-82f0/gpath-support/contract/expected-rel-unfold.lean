import E128Session82f0.GPathSupport.Bridge

/- Independent original-contract guard. SESSION_ID: sess-20261211-2255-82f0.
All donor clauses come from the pinned W9061605 emitter; all fourteen maps
come from the pinned W160 data. The complete donor is an explicit premise.
This guard asserts no donor certificate, all-support coverage, or registered target. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
noncomputable section

namespace E128Expected82f0
open scoped BigOperators

def OriginalEndpoint : Prop :=
  ∀ (w : Fin 11 → ℝ), (∀ i, 0 ≤ w i) →
    (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10) = 1 →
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
    ∃ h : Fin 11 → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧
      (h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 + h 7 + h 8 + h 9 + h 10) = 1/2 ∧
      (∃ p : Fin 11, ∀ i, i ≠ p → h i = 0 ∨ h i = w i) ∧
      2 * ((h 0) * (h 1) + (h 1) * (h 2) + (h 2) * (h 3) + (h 3) * (h 4) + (h 0) * (h 4) + (h 1) * (h 5) + (h 4) * (h 5) + (h 0) * (h 6) + (h 2) * (h 6) + (h 1) * (h 7) + (h 3) * (h 7) + (h 2) * (h 8) + (h 4) * (h 8) + (h 0) * (h 9) + (h 3) * (h 9) + (h 5) * (h 10) + (h 6) * (h 10) + (h 7) * (h 10) + (h 8) * (h 10) + (h 9) * (h 10)) ≤ 1/25

def originalSupportMask : Fin 14 → Nat := ![32638, 32671, 32719, 32733, 32750, 32755, 32764, 49022, 49055, 49103, 49117, 49134, 49139, 49148]

def originalActive (k : Fin 14) (i : W160VegaRounding.V) : Bool :=
  (originalSupportMask k).testBit (match i with | .inl j => j.val | .inr j => 8 + j.val)

private def originalImageLeft : Fin 14 → Fin 8 → Fin 11 :=
  ![![0, 0, 0, 7, 9, 9, 1, 0], ![9, 9, 7, 0, 0, 0, 0, 1], ![9, 7, 7, 0, 0, 0, 1, 1], ![9, 0, 7, 0, 0, 0, 1, 1], ![0, 0, 0, 7, 0, 9, 1, 1], ![0, 0, 0, 0, 1, 1, 9, 7], ![0, 0, 0, 7, 7, 9, 1, 1], ![0, 0, 0, 7, 9, 9, 1, 0], ![9, 9, 7, 0, 0, 0, 0, 1], ![9, 7, 7, 0, 0, 0, 1, 1], ![9, 0, 7, 0, 0, 0, 1, 1], ![0, 0, 0, 7, 0, 9, 1, 1], ![0, 0, 0, 0, 1, 1, 9, 7], ![0, 0, 0, 7, 7, 9, 1, 1]]

private def originalImageRight : Fin 14 → Fin 8 → Fin 11 :=
  ![![4, 3, 2, 6, 10, 5, 8, 0], ![10, 6, 2, 3, 4, 5, 8, 0], ![10, 6, 2, 3, 4, 5, 8, 0], ![10, 6, 2, 3, 4, 5, 8, 0], ![4, 3, 2, 6, 10, 5, 8, 0], ![4, 5, 10, 6, 2, 3, 8, 0], ![4, 3, 2, 6, 10, 5, 8, 0], ![6, 10, 5, 4, 3, 2, 0, 8], ![3, 4, 5, 10, 6, 2, 0, 8], ![3, 4, 5, 10, 6, 2, 0, 8], ![3, 4, 5, 10, 6, 2, 0, 8], ![6, 10, 5, 4, 3, 2, 0, 8], ![6, 2, 3, 4, 5, 10, 0, 8], ![6, 10, 5, 4, 3, 2, 0, 8]]

def originalImage (k : Fin 14) (i : W160VegaRounding.V) : Fin 11 :=
  match i with | .inl j => originalImageLeft k j | .inr j => originalImageRight k j

private def originalNeighbors : Fin 11 → Nat := ![594, 165, 330, 660, 297, 1042, 1029, 1034, 1044, 1033, 992]

def originalRel (i j : Fin 11) : Prop := (originalNeighbors i).testBit j.val = true

theorem endpoint_original_type : E128Session82f0.GPathSupport.Endpoint ↔ OriginalEndpoint := by
  rfl

theorem active_exact_type : ∀ (k : Fin 14) (i : W160VegaRounding.V),
    E128Session82f0.GPathSupport.gActive k i = originalActive k i := by
  decide +kernel

theorem image_exact_type : ∀ (k : Fin 14) (i : W160VegaRounding.V),
    E128Session82f0.GPathSupport.gImage k i = originalImage k i := by
  decide +kernel

theorem relation_exact_type : ∀ (i j : Fin 11),
    E128Session82f0.GPathSupport.rel i j ↔ originalRel i j := by
  unfold originalRel
  decide +kernel

theorem exact_type (target : OriginalEndpoint) (k : Fin 14)
    (w : W160VegaRounding.V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset W160VegaRounding.V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ W160VegaRounding.adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → originalActive k i = true) :
    ∃ (I : Finset W160VegaRounding.V) (j : W160VegaRounding.V),
      j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by
  apply E128Session82f0.GPathSupport.mask_of_gpath_table
    (endpoint_original_type.mpr target) k w hw hn hind hheavy
  intro i hi
  rw [active_exact_type]
  exact support i hi

end E128Expected82f0
