import Mathlib

/-!
Double counting three simultaneous cuts of a linearly ordered point set.
Ranks start at zero. If the largest rank is m, the possible cut positions are
0 through m − 1, where the cut after position i separates i from i + 1.
-/

namespace FourPointLines.StripCuts

open Finset

structure Ranks where
  first : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ
  first_lt_second : first < second
  second_lt_third : second < third
  third_lt_fourth : third < fourth
  deriving DecidableEq

abbrev CutTriple := ℕ × ℕ × ℕ

def cutCube (m : ℕ) : Finset CutTriple :=
  range m ×ˢ (range m ×ˢ range m)

def cutBox (q : Ranks) : Finset CutTriple :=
  Ico q.first q.second ×ˢ (Ico q.second q.third ×ˢ Ico q.third q.fourth)

def gapProduct (q : Ranks) : ℕ :=
  (q.second - q.first) * ((q.third - q.second) * (q.fourth - q.third))

def captured (F : Finset Ranks) (u : CutTriple) : Finset Ranks :=
  F.filter (fun q => u ∈ cutBox q)

theorem cutCube_card (m : ℕ) : (cutCube m).card = m ^ 3 := by
  simp [cutCube, Finset.card_product, pow_succ, Nat.mul_assoc]

theorem cutBox_card (q : Ranks) : (cutBox q).card = gapProduct q := by
  simp [cutBox, Finset.card_product, gapProduct]

theorem cutBox_subset_cube {q : Ranks} {m : ℕ} (h : q.fourth ≤ m) :
    cutBox q ⊆ cutCube m := by
  intro u hu
  simp only [cutBox, cutCube, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hu ⊢
  have h₂ := q.second_lt_third
  have h₃ := q.third_lt_fourth
  omega

theorem cutBox_strict_order {q : Ranks} {u : CutTriple} (hu : u ∈ cutBox q) :
    u.1 < u.2.1 ∧ u.2.1 < u.2.2 := by
  simp only [cutBox, Finset.mem_product, Finset.mem_Ico] at hu
  omega

/-- The number of admissible pairs of a quadruple and a cut triple, in both orders. -/
theorem sum_captured_eq_gap_products (F : Finset Ranks) {m : ℕ}
    (hm : ∀ q ∈ F, q.fourth ≤ m) :
    (∑ q ∈ F, gapProduct q) = ∑ u ∈ cutCube m, (captured F u).card := by
  let relates := fun (q : Ranks) (u : CutTriple) => u ∈ cutBox q
  calc
    (∑ q ∈ F, gapProduct q) = ∑ q ∈ F, ((cutCube m).bipartiteAbove relates q).card := by
      apply Finset.sum_congr rfl
      intro q hq
      have he : (cutCube m).bipartiteAbove relates q = cutBox q := by
        ext u
        change (u ∈ (cutCube m).filter (fun v => v ∈ cutBox q)) ↔ u ∈ cutBox q
        rw [Finset.mem_filter]
        exact ⟨And.right, fun hv => ⟨cutBox_subset_cube (hm q hq) hv, hv⟩⟩
      rw [he, cutBox_card]
    _ = ∑ u ∈ cutCube m, (captured F u).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := F) (t := cutCube m) relates

/-- Some cut triple captures at least the average expressed without division. -/
theorem exists_cut_of_gap_sum (F : Finset Ranks) {m : ℕ} (hmpos : 0 < m)
    (hm : ∀ q ∈ F, q.fourth ≤ m) :
    ∃ u ∈ cutCube m, (∑ q ∈ F, gapProduct q) ≤ m ^ 3 * (captured F u).card := by
  have hcube : (cutCube m).Nonempty := ⟨(0, 0, 0), by simp [cutCube, hmpos]⟩
  obtain ⟨u, hu, hmax⟩ :=
    (cutCube m).exists_max_image (fun v => (captured F v).card) hcube
  refine ⟨u, hu, ?_⟩
  calc
    (∑ q ∈ F, gapProduct q) = ∑ v ∈ cutCube m, (captured F v).card :=
      sum_captured_eq_gap_products F hm
    _ ≤ ∑ _v ∈ cutCube m, (captured F u).card := Finset.sum_le_sum hmax
    _ = m ^ 3 * (captured F u).card := by simp [cutCube_card, Nat.nsmul_eq_mul]

/-- Three ordered cuts exist when every quadruple has three positive gaps at least h. -/
theorem exists_ordered_cut_of_min_gap {F : Finset Ranks} {m h : ℕ}
    (hF : F.Nonempty) (hmpos : 0 < m) (hh : 0 < h)
    (hm : ∀ q ∈ F, q.fourth ≤ m)
    (hg : ∀ q ∈ F, h ≤ q.second - q.first ∧ h ≤ q.third - q.second ∧
      h ≤ q.fourth - q.third) :
    ∃ u ∈ cutCube m, (u.1 < u.2.1 ∧ u.2.1 < u.2.2) ∧
      F.card * h ^ 3 ≤ m ^ 3 * (captured F u).card := by
  obtain ⟨u, hu, htotal⟩ := exists_cut_of_gap_sum F hmpos hm
  have hscore : F.card * h ^ 3 ≤ m ^ 3 * (captured F u).card := by
    apply le_trans _ htotal
    calc
      F.card * h ^ 3 = ∑ _q ∈ F, h ^ 3 := by simp [Nat.nsmul_eq_mul]
      _ ≤ ∑ q ∈ F, gapProduct q := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨h₁, h₂, h₃⟩ := hg q hq
        calc
          h ^ 3 = h * (h * h) := by ring
          _ ≤ gapProduct q := Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
  have hpositive : 0 < (captured F u).card := by
    by_contra hn
    have hz : (captured F u).card = 0 := by omega
    rw [hz, Nat.mul_zero] at hscore
    have hleft : 0 < F.card * h ^ 3 := Nat.mul_pos (Finset.card_pos.mpr hF) (pow_pos hh _)
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpositive
  have hmem : u ∈ cutBox q := (Finset.mem_filter.mp hq).2
  exact ⟨u, hu, cutBox_strict_order hmem, hscore⟩

end FourPointLines.StripCuts
