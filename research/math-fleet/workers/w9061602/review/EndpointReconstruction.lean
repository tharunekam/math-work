import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Tactic

namespace EndpointReview

/-- The shifted marks appearing at either end of a positive cell. -/
def marks (b : ℕ → ℕ) : Set ℕ :=
  {x | ∃ i, 0 < i ∧ 0 < b i ∧ (x = b i ∨ x = b i + i)}

/-- The consistency condition in the proposed reduction's second hypothesis. -/
def Consistent (b : ℕ → ℕ) : Prop :=
  ∀ i j x y : ℕ, 0 < i → 0 < j → 0 < b i → 0 < b j →
    (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
    x < y → b (y - x) = x

theorem gap_value {b : ℕ → ℕ} (hc : Consistent b) {x y : ℕ}
    (hx : x ∈ marks b) (hy : y ∈ marks b) (hxy : x < y) : b (y - x) = x := by
  obtain ⟨i, hi, hbi, hxi⟩ := hx
  obtain ⟨j, hj, hbj, hyj⟩ := hy
  exact hc i j x y hi hj hbi hbj hxi hyj hxy

theorem represents_iff {b : ℕ → ℕ} (hc : Consistent b) {i x : ℕ}
    (hi : 0 < i) (hx : 0 < x) : b i = x ↔ x ∈ marks b ∧ x + i ∈ marks b := by
  constructor
  · intro h
    have hb : 0 < b i := h ▸ hx
    exact ⟨⟨i, hi, hb, Or.inl h.symm⟩, ⟨i, hi, hb, Or.inr (by rw [h])⟩⟩
  · rintro ⟨hleft, hright⟩
    simpa using gap_value hc hleft hright (by omega)

theorem marks_sidon {b : ℕ → ℕ} (hc : Consistent b) : IsSidon (marks b) := by
  intro a ha x hx c hcc y hy hsum
  rcases lt_trichotomy a x with h | h | h
  · have hyc : y < c := by omega
    have hgap : x - a = c - y := by omega
    have heq := gap_value hc ha hx h
    rw [hgap, gap_value hc hy hcc hyc] at heq
    exact Or.inr ⟨heq.symm, by omega⟩
  · exact Or.inl ⟨h, by omega⟩
  · have hcy : c < y := by omega
    have hgap : a - x = y - c := by omega
    have heq := gap_value hc hx ha h
    rw [hgap, gap_value hc hcc hy hcy] at heq
    exact Or.inr ⟨by omega, heq⟩

end EndpointReview

#print axioms EndpointReview.represents_iff
#print axioms EndpointReview.marks_sidon
