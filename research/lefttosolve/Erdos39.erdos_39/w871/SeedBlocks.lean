import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace Erdos39.Seed

/-- Relative marks for dyadic scales 0 through 22. -/
def marks (j : Fin 23) : Finset ℕ :=
  match j.val with
  | 17 => {0, 1}
  | 18 => {0, 2}
  | 19 => {0, 3}
  | 20 => {0, 4, 9}
  | 21 => {0, 6, 13}
  | 22 => {0, 8, 18, 29}
  | _ => {0}

def points (j : Fin 23) : Finset ℕ :=
  (marks j).image (fun x => 2 ^ j.val + x)

/-- The scale carrying a given positive difference of seed marks. -/
private def gapLabel : ℕ → ℕ
  | 1 => 17
  | 2 => 18
  | 3 => 19
  | 4 | 5 | 9 => 20
  | 6 | 7 | 13 => 21
  | 8 | 10 | 11 | 18 | 21 | 29 => 22
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem marks_bounds : ∀ (j : Fin 23),
    0 < (marks j).card ∧
    ((marks j).card - 1) ^ 2 * (j.val + 2) ^ 4 < 2 ^ j.val ∧
    2 ^ j.val ≤ (marks j).card ^ 2 * (j.val + 2) ^ 4 ∧
    ∀ a : ↥(marks j), a.val < 2 ^ j.val ∧ a.val ≤ 29 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem marks_sums : ∀ (j : Fin 23) (a b c d : ↥(marks j)),
    a.val + c.val = b.val + d.val →
      (a.val = b.val ∧ c.val = d.val) ∨ (a.val = d.val ∧ c.val = b.val) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
private theorem marks_label : ∀ (j : Fin 23) (a b : ↥(marks j)),
    a.val < b.val → gapLabel (b.val - a.val) = j.val := by decide

theorem points_card (j : Fin 23) : (points j).card = (marks j).card := by
  unfold points
  exact Finset.card_image_of_injective _ (by intro a b h; exact Nat.add_left_cancel h)

theorem points_size (j : Fin 23) :
    0 < (points j).card ∧
    ((points j).card - 1) ^ 2 * (j.val + 2) ^ 4 < 2 ^ j.val ∧
    2 ^ j.val ≤ (points j).card ^ 2 * (j.val + 2) ^ 4 := by
  rw [points_card]
  exact ⟨(marks_bounds j).1, (marks_bounds j).2.1, (marks_bounds j).2.2.1⟩

theorem points_subset (j : Fin 23) :
    points j ⊆ Finset.Ico (2 ^ j.val) (2 ^ (j.val + 1)) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have h := ((marks_bounds j).2.2.2 ⟨a, ha⟩).1
  change a < 2 ^ j.val at h
  rw [pow_succ]
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

theorem points_isSidon (j : Fin 23) : IsSidon (points j : Set ℕ) := by
  intro a ha b hb c hc d hd he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
  have hs := marks_sums j ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ⟨z, hz⟩
    (show u + w = v + z by omega)
  change (u = v ∧ w = z) ∨ (u = z ∧ w = v) at hs
  rcases hs with ⟨huv, hwz⟩ | ⟨huz, hwv⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem points_gap_label (j : Fin 23) {a b : ℕ}
    (ha : a ∈ points j) (hb : b ∈ points j) (hab : a < b) :
    gapLabel (b - a) = j.val := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  have he : (2 ^ j.val + v) - (2 ^ j.val + u) = v - u := by omega
  rw [he]
  exact marks_label j ⟨u, hu⟩ ⟨v, hv⟩ (show u < v by omega)

theorem seed_gap_ne {j k : Fin 23} (hjk : j ≠ k) {a b c d : ℕ}
    (ha : a ∈ points j) (hb : b ∈ points j) (hc : c ∈ points k) (hd : d ∈ points k)
    (hab : a < b) (hcd : c < d) : b - a ≠ d - c := by
  intro he
  apply hjk
  apply Fin.ext
  calc
    j.val = gapLabel (b - a) := (points_gap_label j ha hb hab).symm
    _ = gapLabel (d - c) := congrArg gapLabel he
    _ = k.val := points_gap_label k hc hd hcd

theorem seed_gap_le (j : Fin 23) {a b : ℕ} (ha : a ∈ points j) (hb : b ∈ points j) :
    b - a ≤ 29 := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  have h := ((marks_bounds j).2.2.2 ⟨v, hv⟩).2
  change v ≤ 29 at h
  omega

/-- Every global set containing these placed blocks has a mixed-sum collision.
The seed certifies local difference packing only. -/
theorem seed_superset_not_sidon {A : Set ℕ}
    (hcover : ∀ j : Fin 23, (points j : Set ℕ) ⊆ A) : ¬IsSidon A := by
  have ha : 1 ∈ A := hcover 0 (show 1 ∈ points 0 by decide)
  have hb : 2 ∈ A := hcover 1 (show 2 ∈ points 1 by decide)
  have hc : 131072 ∈ A := hcover 17 (show 131072 ∈ points 17 by decide)
  have hd : 131073 ∈ A := hcover 17 (show 131073 ∈ points 17 by decide)
  intro hA
  have h := hA 1 ha 2 hb 131073 hd 131072 hc (by decide)
  omega

end Erdos39.Seed
