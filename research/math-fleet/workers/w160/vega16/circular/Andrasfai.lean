import Mathlib

/-! A finite weighted version of the forward-interval argument of Bedenknecht, Mota, Reiher and Schacht (Proposition 3.1). The minimum-prefix observation replaces its periodic walk. -/

namespace W160Andrasfai

abbrev V := Fin 11
abbrev Weight := V → ℝ

def mass (w : Weight) : ℝ := w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10

def energy (w : Weight) : ℝ := 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))

def window (w : Weight) : Weight := ![w 0 + w 1 + w 2 + w 3, w 1 + w 2 + w 3 + w 4, w 2 + w 3 + w 4 + w 5, w 3 + w 4 + w 5 + w 6, w 4 + w 5 + w 6 + w 7, w 5 + w 6 + w 7 + w 8, w 6 + w 7 + w 8 + w 9, w 7 + w 8 + w 9 + w 10, w 8 + w 9 + w 10 + w 0, w 9 + w 10 + w 0 + w 1, w 10 + w 0 + w 1 + w 2]

noncomputable def charge (w : Weight) : Weight := ![w 0 * (w 0 / 2 + w 1 + w 2 + w 3 - 3 / 10), w 1 * (w 1 / 2 + w 2 + w 3 + w 4 - 3 / 10), w 2 * (w 2 / 2 + w 3 + w 4 + w 5 - 3 / 10), w 3 * (w 3 / 2 + w 4 + w 5 + w 6 - 3 / 10), w 4 * (w 4 / 2 + w 5 + w 6 + w 7 - 3 / 10), w 5 * (w 5 / 2 + w 6 + w 7 + w 8 - 3 / 10), w 6 * (w 6 / 2 + w 7 + w 8 + w 9 - 3 / 10), w 7 * (w 7 / 2 + w 8 + w 9 + w 10 - 3 / 10), w 8 * (w 8 / 2 + w 9 + w 10 + w 0 - 3 / 10), w 9 * (w 9 / 2 + w 10 + w 0 + w 1 - 3 / 10), w 10 * (w 10 / 2 + w 0 + w 1 + w 2 - 3 / 10)]

private def rot (r : V) (w : Weight) : Weight :=
  (![![w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10], ![w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 0], ![w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 0, w 1], ![w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 0, w 1, w 2], ![w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 0, w 1, w 2, w 3], ![w 5, w 6, w 7, w 8, w 9, w 10, w 0, w 1, w 2, w 3, w 4], ![w 6, w 7, w 8, w 9, w 10, w 0, w 1, w 2, w 3, w 4, w 5], ![w 7, w 8, w 9, w 10, w 0, w 1, w 2, w 3, w 4, w 5, w 6], ![w 8, w 9, w 10, w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7], ![w 9, w 10, w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8], ![w 10, w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9]] : V → Weight) r

private def inv : V → V := ![0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]

private def prefixMass (t : Weight) : Weight := ![0, t 0, t 0 + t 1, t 0 + t 1 + t 2, t 0 + t 1 + t 2 + t 3, t 0 + t 1 + t 2 + t 3 + t 4, t 0 + t 1 + t 2 + t 3 + t 4 + t 5, t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6, t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7, t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8, t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9]

private def Ready (t : Weight) : Prop := 0 ≤ t 0 ∧ 0 ≤ t 0 + t 1 ∧ 0 ≤ t 0 + t 1 + t 2 ∧ 0 ≤ t 0 + t 1 + t 2 + t 3

def Sparse (w : Weight) : Prop :=
  ∃ s : Weight, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ mass s = 1 / 2 ∧ 25 * energy s ≤ 1

private theorem totalCharge (w : Weight) (hw : ∀ i, 0 ≤ w i) (hm : mass w = 1)
    (hh : ∀ i, window w i ≤ 2 / 5) : 0 ≤ mass (charge w) := by
  have h0 : 0 ≤ w 0 * (2 / 5 - (w 4 + w 5 + w 6 + w 7)) :=
    mul_nonneg (hw 0) (sub_nonneg.mpr (hh 4))
  have h1 : 0 ≤ w 1 * (2 / 5 - (w 5 + w 6 + w 7 + w 8)) :=
    mul_nonneg (hw 1) (sub_nonneg.mpr (hh 5))
  have h2 : 0 ≤ w 2 * (2 / 5 - (w 6 + w 7 + w 8 + w 9)) :=
    mul_nonneg (hw 2) (sub_nonneg.mpr (hh 6))
  have h3 : 0 ≤ w 3 * (2 / 5 - (w 7 + w 8 + w 9 + w 10)) :=
    mul_nonneg (hw 3) (sub_nonneg.mpr (hh 7))
  have h4 : 0 ≤ w 4 * (2 / 5 - (w 8 + w 9 + w 10 + w 0)) :=
    mul_nonneg (hw 4) (sub_nonneg.mpr (hh 8))
  have h5 : 0 ≤ w 5 * (2 / 5 - (w 9 + w 10 + w 0 + w 1)) :=
    mul_nonneg (hw 5) (sub_nonneg.mpr (hh 9))
  have h6 : 0 ≤ w 6 * (2 / 5 - (w 10 + w 0 + w 1 + w 2)) :=
    mul_nonneg (hw 6) (sub_nonneg.mpr (hh 10))
  have h7 : 0 ≤ w 7 * (2 / 5 - (w 0 + w 1 + w 2 + w 3)) :=
    mul_nonneg (hw 7) (sub_nonneg.mpr (hh 0))
  have h8 : 0 ≤ w 8 * (2 / 5 - (w 1 + w 2 + w 3 + w 4)) :=
    mul_nonneg (hw 8) (sub_nonneg.mpr (hh 1))
  have h9 : 0 ≤ w 9 * (2 / 5 - (w 2 + w 3 + w 4 + w 5)) :=
    mul_nonneg (hw 9) (sub_nonneg.mpr (hh 2))
  have h10 : 0 ≤ w 10 * (2 / 5 - (w 3 + w 4 + w 5 + w 6)) :=
    mul_nonneg (hw 10) (sub_nonneg.mpr (hh 3))
  have hdeg : 0 ≤ w 0 * (2 / 5 - (w 4 + w 5 + w 6 + w 7)) + w 1 * (2 / 5 - (w 5 + w 6 + w 7 + w 8)) + w 2 * (2 / 5 - (w 6 + w 7 + w 8 + w 9)) + w 3 * (2 / 5 - (w 7 + w 8 + w 9 + w 10)) + w 4 * (2 / 5 - (w 8 + w 9 + w 10 + w 0)) + w 5 * (2 / 5 - (w 9 + w 10 + w 0 + w 1)) + w 6 * (2 / 5 - (w 10 + w 0 + w 1 + w 2)) + w 7 * (2 / 5 - (w 0 + w 1 + w 2 + w 3)) + w 8 * (2 / 5 - (w 1 + w 2 + w 3 + w 4)) + w 9 * (2 / 5 - (w 2 + w 3 + w 4 + w 5)) + w 10 * (2 / 5 - (w 3 + w 4 + w 5 + w 6)) := by linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have hident : 2 * mass (charge w) = (w 0 * (2 / 5 - (w 4 + w 5 + w 6 + w 7)) + w 1 * (2 / 5 - (w 5 + w 6 + w 7 + w 8)) + w 2 * (2 / 5 - (w 6 + w 7 + w 8 + w 9)) + w 3 * (2 / 5 - (w 7 + w 8 + w 9 + w 10)) + w 4 * (2 / 5 - (w 8 + w 9 + w 10 + w 0)) + w 5 * (2 / 5 - (w 9 + w 10 + w 0 + w 1)) + w 6 * (2 / 5 - (w 10 + w 0 + w 1 + w 2)) + w 7 * (2 / 5 - (w 0 + w 1 + w 2 + w 3)) + w 8 * (2 / 5 - (w 1 + w 2 + w 3 + w 4)) + w 9 * (2 / 5 - (w 2 + w 3 + w 4 + w 5)) + w 10 * (2 / 5 - (w 3 + w 4 + w 5 + w 6))) + (mass w)^2 - mass w := by
    change 2 * (w 0 * (w 0 / 2 + w 1 + w 2 + w 3 - 3 / 10) + w 1 * (w 1 / 2 + w 2 + w 3 + w 4 - 3 / 10) + w 2 * (w 2 / 2 + w 3 + w 4 + w 5 - 3 / 10) + w 3 * (w 3 / 2 + w 4 + w 5 + w 6 - 3 / 10) + w 4 * (w 4 / 2 + w 5 + w 6 + w 7 - 3 / 10) + w 5 * (w 5 / 2 + w 6 + w 7 + w 8 - 3 / 10) + w 6 * (w 6 / 2 + w 7 + w 8 + w 9 - 3 / 10) + w 7 * (w 7 / 2 + w 8 + w 9 + w 10 - 3 / 10) + w 8 * (w 8 / 2 + w 9 + w 10 + w 0 - 3 / 10) + w 9 * (w 9 / 2 + w 10 + w 0 + w 1 - 3 / 10) + w 10 * (w 10 / 2 + w 0 + w 1 + w 2 - 3 / 10)) = (w 0 * (2 / 5 - (w 4 + w 5 + w 6 + w 7)) + w 1 * (2 / 5 - (w 5 + w 6 + w 7 + w 8)) + w 2 * (2 / 5 - (w 6 + w 7 + w 8 + w 9)) + w 3 * (2 / 5 - (w 7 + w 8 + w 9 + w 10)) + w 4 * (2 / 5 - (w 8 + w 9 + w 10 + w 0)) + w 5 * (2 / 5 - (w 9 + w 10 + w 0 + w 1)) + w 6 * (2 / 5 - (w 10 + w 0 + w 1 + w 2)) + w 7 * (2 / 5 - (w 0 + w 1 + w 2 + w 3)) + w 8 * (2 / 5 - (w 1 + w 2 + w 3 + w 4)) + w 9 * (2 / 5 - (w 2 + w 3 + w 4 + w 5)) + w 10 * (2 / 5 - (w 3 + w 4 + w 5 + w 6))) + (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10)^2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10)
    ring
  rw [hm] at hident
  linarith only [hdeg, hident]

private theorem start (t : Weight) (ht : 0 ≤ mass t) : ∃ r : V, Ready (rot r t) := by
  classical
  obtain ⟨r, _, hr⟩ := Finset.exists_min_image (Finset.univ : Finset V) (prefixMass t) Finset.univ_nonempty
  refine ⟨r, ?_⟩
  change 0 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 + t 10 at ht
  fin_cases r
  · change 0 ≤ t 0 ∧ 0 ≤ t 0 + t 1 ∧ 0 ≤ t 0 + t 1 + t 2 ∧ 0 ≤ t 0 + t 1 + t 2 + t 3
    have h1 : 0 ≤ t 0 := hr (1 : V) (Finset.mem_univ _)
    have h2 : 0 ≤ t 0 + t 1 := hr (2 : V) (Finset.mem_univ _)
    have h3 : 0 ≤ t 0 + t 1 + t 2 := hr (3 : V) (Finset.mem_univ _)
    have h4 : 0 ≤ t 0 + t 1 + t 2 + t 3 := hr (4 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 1 ∧ 0 ≤ t 1 + t 2 ∧ 0 ≤ t 1 + t 2 + t 3 ∧ 0 ≤ t 1 + t 2 + t 3 + t 4
    have h1 : t 0 ≤ t 0 + t 1 := hr (2 : V) (Finset.mem_univ _)
    have h2 : t 0 ≤ t 0 + t 1 + t 2 := hr (3 : V) (Finset.mem_univ _)
    have h3 : t 0 ≤ t 0 + t 1 + t 2 + t 3 := hr (4 : V) (Finset.mem_univ _)
    have h4 : t 0 ≤ t 0 + t 1 + t 2 + t 3 + t 4 := hr (5 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 2 ∧ 0 ≤ t 2 + t 3 ∧ 0 ≤ t 2 + t 3 + t 4 ∧ 0 ≤ t 2 + t 3 + t 4 + t 5
    have h1 : t 0 + t 1 ≤ t 0 + t 1 + t 2 := hr (3 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 ≤ t 0 + t 1 + t 2 + t 3 := hr (4 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 ≤ t 0 + t 1 + t 2 + t 3 + t 4 := hr (5 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 := hr (6 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 3 ∧ 0 ≤ t 3 + t 4 ∧ 0 ≤ t 3 + t 4 + t 5 ∧ 0 ≤ t 3 + t 4 + t 5 + t 6
    have h1 : t 0 + t 1 + t 2 ≤ t 0 + t 1 + t 2 + t 3 := hr (4 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 + t 2 ≤ t 0 + t 1 + t 2 + t 3 + t 4 := hr (5 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 + t 2 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 := hr (6 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 + t 2 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 := hr (7 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 4 ∧ 0 ≤ t 4 + t 5 ∧ 0 ≤ t 4 + t 5 + t 6 ∧ 0 ≤ t 4 + t 5 + t 6 + t 7
    have h1 : t 0 + t 1 + t 2 + t 3 ≤ t 0 + t 1 + t 2 + t 3 + t 4 := hr (5 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 + t 2 + t 3 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 := hr (6 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 + t 2 + t 3 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 := hr (7 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 + t 2 + t 3 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := hr (8 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 5 ∧ 0 ≤ t 5 + t 6 ∧ 0 ≤ t 5 + t 6 + t 7 ∧ 0 ≤ t 5 + t 6 + t 7 + t 8
    have h1 : t 0 + t 1 + t 2 + t 3 + t 4 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 := hr (6 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 + t 2 + t 3 + t 4 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 := hr (7 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 + t 2 + t 3 + t 4 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := hr (8 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 + t 2 + t 3 + t 4 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 := hr (9 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 6 ∧ 0 ≤ t 6 + t 7 ∧ 0 ≤ t 6 + t 7 + t 8 ∧ 0 ≤ t 6 + t 7 + t 8 + t 9
    have h1 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 := hr (7 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := hr (8 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 := hr (9 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 := hr (10 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 7 ∧ 0 ≤ t 7 + t 8 ∧ 0 ≤ t 7 + t 8 + t 9 ∧ 0 ≤ t 7 + t 8 + t 9 + t 10
    have h1 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 := hr (8 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 := hr (9 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 := hr (10 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 ≤ 0 := hr (0 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 8 ∧ 0 ≤ t 8 + t 9 ∧ 0 ≤ t 8 + t 9 + t 10 ∧ 0 ≤ t 8 + t 9 + t 10 + t 0
    have h1 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 := hr (9 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 := hr (10 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 ≤ 0 := hr (0 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 ≤ t 0 := hr (1 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 9 ∧ 0 ≤ t 9 + t 10 ∧ 0 ≤ t 9 + t 10 + t 0 ∧ 0 ≤ t 9 + t 10 + t 0 + t 1
    have h1 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 ≤ t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 := hr (10 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 ≤ 0 := hr (0 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 ≤ t 0 := hr (1 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 ≤ t 0 + t 1 := hr (2 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩
  · change 0 ≤ t 10 ∧ 0 ≤ t 10 + t 0 ∧ 0 ≤ t 10 + t 0 + t 1 ∧ 0 ≤ t 10 + t 0 + t 1 + t 2
    have h1 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 ≤ 0 := hr (0 : V) (Finset.mem_univ _)
    have h2 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 ≤ t 0 := hr (1 : V) (Finset.mem_univ _)
    have h3 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 ≤ t 0 + t 1 := hr (2 : V) (Finset.mem_univ _)
    have h4 : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 ≤ t 0 + t 1 + t 2 := hr (3 : V) (Finset.mem_univ _)
    exact ⟨by linarith only [h1, ht], by linarith only [h2, ht], by linarith only [h3, ht], by linarith only [h4, ht]⟩

private theorem endpoint (w : Weight) (hw : ∀ i, 0 ≤ w i) (hm : mass w = 1)
    (hh : ∀ i, window w i ≤ 2 / 5) (hr : Ready (charge w)) : Sparse w := by
  rcases hr with ⟨h1, h2, h3, h4⟩
  have first_window := hh 0
  change w 0 + w 1 + w 2 + w 3 ≤ 2 / 5 at first_window
  have first : w 0 + w 1 + w 2 + w 3 ≤ 1 / 2 := first_window.trans (by norm_num)
  have last : 1 / 2 ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 := by
    change w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 = 1 at hm
    have last_window := hh 7
    change w 7 + w 8 + w 9 + w 10 ≤ 2 / 5 at last_window
    linarith only [hm, last_window, hw 7]
  by_cases hnext4 : 1 / 2 ≤ w 0 + w 1 + w 2 + w 3 + w 4
  · let s : Weight := ![w 0, w 1, w 2, w 3, 1 / 2 - (w 0 + w 1 + w 2 + w 3), 0, 0, 0, 0, 0, 0]
    have h0 : 0 ≤ 1 / 2 - (w 0 + w 1 + w 2 + w 3) := by linarith only [first]
    have hc : 1 / 2 - (w 0 + w 1 + w 2 + w 3) ≤ w 4 := by linarith only [hnext4]
    have hid : 1 / 25 - energy s = (w 0 - 1 / 5)^2 + 2 * ((charge w 0)) := by
      change 1 / 25 - 2 * ((w 0) * (1 / 2 - (w 0 + w 1 + w 2 + w 3)) + (w 0) * (0) + (w 0) * (0) + (w 0) * (0) + (w 1) * (0) + (w 1) * (0) + (w 1) * (0) + (w 1) * (0) + (w 2) * (0) + (w 2) * (0) + (w 2) * (0) + (w 2) * (0) + (w 3) * (0) + (w 3) * (0) + (w 3) * (0) + (w 3) * (0) + (1 / 2 - (w 0 + w 1 + w 2 + w 3)) * (0) + (1 / 2 - (w 0 + w 1 + w 2 + w 3)) * (0) + (1 / 2 - (w 0 + w 1 + w 2 + w 3)) * (0) + (0) * (0) + (0) * (0) + (0) * (0)) = (w 0 - 1 / 5)^2 + 2 * (w 0 * (w 0 / 2 + w 1 + w 2 + w 3 - 3 / 10))
      ring
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact ⟨le_rfl, hw _⟩ | exact ⟨hw _, le_rfl⟩ | exact ⟨h0, hc⟩
    · change (w 0) + (w 1) + (w 2) + (w 3) + (1 / 2 - (w 0 + w 1 + w 2 + w 3)) + (0) + (0) + (0) + (0) + (0) + (0) = 1 / 2
      ring
    · linarith only [hid, sq_nonneg (w 0 - 1 / 5), h1]
  have hprev4 : w 0 + w 1 + w 2 + w 3 + w 4 ≤ 1 / 2 := le_of_lt (lt_of_not_ge hnext4)
  by_cases hnext5 : 1 / 2 ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5
  · let s : Weight := ![w 0, w 1, w 2, w 3, w 4, 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4), 0, 0, 0, 0, 0]
    have h0 : 0 ≤ 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4) := by linarith only [hprev4]
    have hc : 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4) ≤ w 5 := by linarith only [hnext5]
    have hid : 1 / 25 - energy s = (w 0 + w 1 - 1 / 5)^2 + 2 * ((charge w 0) + (charge w 1)) := by
      change 1 / 25 - 2 * ((w 0) * (w 4) + (w 0) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4)) + (w 0) * (0) + (w 0) * (0) + (w 1) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4)) + (w 1) * (0) + (w 1) * (0) + (w 1) * (0) + (w 2) * (0) + (w 2) * (0) + (w 2) * (0) + (w 2) * (0) + (w 3) * (0) + (w 3) * (0) + (w 3) * (0) + (w 3) * (0) + (w 4) * (0) + (w 4) * (0) + (w 4) * (0) + (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4)) * (0) + (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4)) * (0) + (0) * (0)) = (w 0 + w 1 - 1 / 5)^2 + 2 * (w 0 * (w 0 / 2 + w 1 + w 2 + w 3 - 3 / 10) + w 1 * (w 1 / 2 + w 2 + w 3 + w 4 - 3 / 10))
      ring
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact ⟨le_rfl, hw _⟩ | exact ⟨hw _, le_rfl⟩ | exact ⟨h0, hc⟩
    · change (w 0) + (w 1) + (w 2) + (w 3) + (w 4) + (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4)) + (0) + (0) + (0) + (0) + (0) = 1 / 2
      ring
    · linarith only [hid, sq_nonneg (w 0 + w 1 - 1 / 5), h2]
  have hprev5 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 ≤ 1 / 2 := le_of_lt (lt_of_not_ge hnext5)
  by_cases hnext6 : 1 / 2 ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6
  · let s : Weight := ![w 0, w 1, w 2, w 3, w 4, w 5, 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5), 0, 0, 0, 0]
    have h0 : 0 ≤ 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5) := by linarith only [hprev5]
    have hc : 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5) ≤ w 6 := by linarith only [hnext6]
    have hid : 1 / 25 - energy s = (w 0 + w 1 + w 2 - 1 / 5)^2 + 2 * ((charge w 0) + (charge w 1) + (charge w 2)) := by
      change 1 / 25 - 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5)) + (w 0) * (0) + (w 1) * (w 5) + (w 1) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5)) + (w 1) * (0) + (w 1) * (0) + (w 2) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5)) + (w 2) * (0) + (w 2) * (0) + (w 2) * (0) + (w 3) * (0) + (w 3) * (0) + (w 3) * (0) + (w 3) * (0) + (w 4) * (0) + (w 4) * (0) + (w 4) * (0) + (w 5) * (0) + (w 5) * (0) + (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5)) * (0)) = (w 0 + w 1 + w 2 - 1 / 5)^2 + 2 * (w 0 * (w 0 / 2 + w 1 + w 2 + w 3 - 3 / 10) + w 1 * (w 1 / 2 + w 2 + w 3 + w 4 - 3 / 10) + w 2 * (w 2 / 2 + w 3 + w 4 + w 5 - 3 / 10))
      ring
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> first | exact ⟨le_rfl, hw _⟩ | exact ⟨hw _, le_rfl⟩ | exact ⟨h0, hc⟩
    · change (w 0) + (w 1) + (w 2) + (w 3) + (w 4) + (w 5) + (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5)) + (0) + (0) + (0) + (0) = 1 / 2
      ring
    · linarith only [hid, sq_nonneg (w 0 + w 1 + w 2 - 1 / 5), h3]
  have hprev6 : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 ≤ 1 / 2 := le_of_lt (lt_of_not_ge hnext6)
  let s : Weight := ![w 0, w 1, w 2, w 3, w 4, w 5, w 6, 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6), 0, 0, 0]
  have h0 : 0 ≤ 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6) := by linarith only [hprev6]
  have hc : 1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6) ≤ w 7 := by linarith only [last]
  have hid : 1 / 25 - energy s = (w 0 + w 1 + w 2 + w 3 - 1 / 5)^2 + 2 * ((charge w 0) + (charge w 1) + (charge w 2) + (charge w 3)) := by
    change 1 / 25 - 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)) + (w 1) * (0) + (w 2) * (w 6) + (w 2) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)) + (w 2) * (0) + (w 2) * (0) + (w 3) * (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)) + (w 3) * (0) + (w 3) * (0) + (w 3) * (0) + (w 4) * (0) + (w 4) * (0) + (w 4) * (0) + (w 5) * (0) + (w 5) * (0) + (w 6) * (0)) = (w 0 + w 1 + w 2 + w 3 - 1 / 5)^2 + 2 * (w 0 * (w 0 / 2 + w 1 + w 2 + w 3 - 3 / 10) + w 1 * (w 1 / 2 + w 2 + w 3 + w 4 - 3 / 10) + w 2 * (w 2 / 2 + w 3 + w 4 + w 5 - 3 / 10) + w 3 * (w 3 / 2 + w 4 + w 5 + w 6 - 3 / 10))
    ring
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact ⟨le_rfl, hw _⟩ | exact ⟨hw _, le_rfl⟩ | exact ⟨h0, hc⟩
  · change (w 0) + (w 1) + (w 2) + (w 3) + (w 4) + (w 5) + (w 6) + (1 / 2 - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)) + (0) + (0) + (0) = 1 / 2
    ring
  · linarith only [hid, sq_nonneg (w 0 + w 1 + w 2 + w 3 - 1 / 5), h4]

private theorem mass_rot (r : V) (w : Weight) : mass (rot r w) = mass w := by
  fin_cases r
  · change w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 0 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 0 + w 1 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 0 + w 1 + w 2 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 0 + w 1 + w 2 + w 3 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 5 + w 6 + w 7 + w 8 + w 9 + w 10 + w 0 + w 1 + w 2 + w 3 + w 4 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 6 + w 7 + w 8 + w 9 + w 10 + w 0 + w 1 + w 2 + w 3 + w 4 + w 5 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 7 + w 8 + w 9 + w 10 + w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 8 + w 9 + w 10 + w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 9 + w 10 + w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring
  · change w 10 + w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 + w 9 + w 10
    ring

set_option maxHeartbeats 2000000 in
private theorem energy_rot (r : V) (w : Weight) : energy (rot r w) = energy w := by
  fin_cases r
  · change 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 4) * (w 0) + (w 5) * (w 9) + (w 5) * (w 10) + (w 5) * (w 0) + (w 6) * (w 10) + (w 6) * (w 0) + (w 7) * (w 0)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 4) * (w 0) + (w 5) * (w 9) + (w 5) * (w 10) + (w 5) * (w 0) + (w 5) * (w 1) + (w 6) * (w 10) + (w 6) * (w 0) + (w 6) * (w 1) + (w 7) * (w 0) + (w 7) * (w 1) + (w 8) * (w 1)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 4) * (w 0) + (w 5) * (w 9) + (w 5) * (w 10) + (w 5) * (w 0) + (w 5) * (w 1) + (w 6) * (w 10) + (w 6) * (w 0) + (w 6) * (w 1) + (w 6) * (w 2) + (w 7) * (w 0) + (w 7) * (w 1) + (w 7) * (w 2) + (w 8) * (w 1) + (w 8) * (w 2) + (w 9) * (w 2)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 4) * (w 0) + (w 5) * (w 9) + (w 5) * (w 10) + (w 5) * (w 0) + (w 5) * (w 1) + (w 6) * (w 10) + (w 6) * (w 0) + (w 6) * (w 1) + (w 6) * (w 2) + (w 7) * (w 0) + (w 7) * (w 1) + (w 7) * (w 2) + (w 7) * (w 3) + (w 8) * (w 1) + (w 8) * (w 2) + (w 8) * (w 3) + (w 9) * (w 2) + (w 9) * (w 3) + (w 10) * (w 3)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 5) * (w 9) + (w 5) * (w 10) + (w 5) * (w 0) + (w 5) * (w 1) + (w 6) * (w 10) + (w 6) * (w 0) + (w 6) * (w 1) + (w 6) * (w 2) + (w 7) * (w 0) + (w 7) * (w 1) + (w 7) * (w 2) + (w 7) * (w 3) + (w 8) * (w 1) + (w 8) * (w 2) + (w 8) * (w 3) + (w 8) * (w 4) + (w 9) * (w 2) + (w 9) * (w 3) + (w 9) * (w 4) + (w 10) * (w 3) + (w 10) * (w 4) + (w 0) * (w 4)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 6) * (w 10) + (w 6) * (w 0) + (w 6) * (w 1) + (w 6) * (w 2) + (w 7) * (w 0) + (w 7) * (w 1) + (w 7) * (w 2) + (w 7) * (w 3) + (w 8) * (w 1) + (w 8) * (w 2) + (w 8) * (w 3) + (w 8) * (w 4) + (w 9) * (w 2) + (w 9) * (w 3) + (w 9) * (w 4) + (w 9) * (w 5) + (w 10) * (w 3) + (w 10) * (w 4) + (w 10) * (w 5) + (w 0) * (w 4) + (w 0) * (w 5) + (w 1) * (w 5)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 7) * (w 0) + (w 7) * (w 1) + (w 7) * (w 2) + (w 7) * (w 3) + (w 8) * (w 1) + (w 8) * (w 2) + (w 8) * (w 3) + (w 8) * (w 4) + (w 9) * (w 2) + (w 9) * (w 3) + (w 9) * (w 4) + (w 9) * (w 5) + (w 10) * (w 3) + (w 10) * (w 4) + (w 10) * (w 5) + (w 10) * (w 6) + (w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 1) * (w 5) + (w 1) * (w 6) + (w 2) * (w 6)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 8) * (w 1) + (w 8) * (w 2) + (w 8) * (w 3) + (w 8) * (w 4) + (w 9) * (w 2) + (w 9) * (w 3) + (w 9) * (w 4) + (w 9) * (w 5) + (w 10) * (w 3) + (w 10) * (w 4) + (w 10) * (w 5) + (w 10) * (w 6) + (w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 2) * (w 6) + (w 2) * (w 7) + (w 3) * (w 7)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 9) * (w 2) + (w 9) * (w 3) + (w 9) * (w 4) + (w 9) * (w 5) + (w 10) * (w 3) + (w 10) * (w 4) + (w 10) * (w 5) + (w 10) * (w 6) + (w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 3) * (w 7) + (w 3) * (w 8) + (w 4) * (w 8)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring
  · change 2 * ((w 10) * (w 3) + (w 10) * (w 4) + (w 10) * (w 5) + (w 10) * (w 6) + (w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 4) * (w 8) + (w 4) * (w 9) + (w 5) * (w 9)) = 2 * ((w 0) * (w 4) + (w 0) * (w 5) + (w 0) * (w 6) + (w 0) * (w 7) + (w 1) * (w 5) + (w 1) * (w 6) + (w 1) * (w 7) + (w 1) * (w 8) + (w 2) * (w 6) + (w 2) * (w 7) + (w 2) * (w 8) + (w 2) * (w 9) + (w 3) * (w 7) + (w 3) * (w 8) + (w 3) * (w 9) + (w 3) * (w 10) + (w 4) * (w 8) + (w 4) * (w 9) + (w 4) * (w 10) + (w 5) * (w 9) + (w 5) * (w 10) + (w 6) * (w 10))
    ring

set_option maxHeartbeats 2000000 in
private theorem rot_dom (s w : Weight) (h : ∀ i, 0 ≤ s i ∧ s i ≤ w i) (r j : V) :
    0 ≤ rot r s j ∧ rot r s j ≤ rot r w j := by
  fin_cases r <;> fin_cases j <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5 | exact h 6 | exact h 7 | exact h 8 | exact h 9 | exact h 10

set_option maxHeartbeats 2000000 in
private theorem rot_inv (r : V) (w : Weight) : rot (inv r) (rot r w) = w := by
  funext j
  fin_cases r <;> fin_cases j <;> rfl

set_option maxHeartbeats 2000000 in
private theorem charge_rot (r : V) (w : Weight) : charge (rot r w) = rot r (charge w) := by
  funext j
  fin_cases r <;> fin_cases j <;> rfl

set_option maxHeartbeats 2000000 in
theorem sparse_half (w : Weight) (hw : ∀ i, 0 ≤ w i) (hm : mass w = 1)
    (hh : ∀ i, window w i ≤ 2 / 5) : Sparse w := by
  obtain ⟨r, hstart⟩ := start (charge w) (totalCharge w hw hm hh)
  have hwr : ∀ j, 0 ≤ rot r w j := by
    intro j
    fin_cases r <;> fin_cases j <;> first | exact hw 0 | exact hw 1 | exact hw 2 | exact hw 3 | exact hw 4 | exact hw 5 | exact hw 6 | exact hw 7 | exact hw 8 | exact hw 9 | exact hw 10
  have hwin : ∀ j, window (rot r w) j ≤ 2 / 5 := by
    intro j
    fin_cases r <;> fin_cases j <;> first | exact hh 0 | exact hh 1 | exact hh 2 | exact hh 3 | exact hh 4 | exact hh 5 | exact hh 6 | exact hh 7 | exact hh 8 | exact hh 9 | exact hh 10
  rw [← charge_rot] at hstart
  obtain ⟨s, hs, hmass, hcost⟩ := endpoint (rot r w) hwr ((mass_rot r w).trans hm) hwin hstart
  refine ⟨rot (inv r) s, ?_, (mass_rot _ _).trans hmass, ?_⟩
  · intro j
    have h := rot_dom s (rot r w) hs (inv r) j
    rwa [rot_inv] at h
  · rwa [energy_rot]

end W160Andrasfai
