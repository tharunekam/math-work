import W96SidonUnion

/-! Two arcs of length one quarter, centered at zero and one half, for Sidon gluing. -/

namespace W96QuarterArcs

/-- Twice the phase is within one quarter of an integer of the specified parity. -/
def nearParity (α : ℝ) (tag : ℤ) (x : ℕ) : Prop :=
  ∃ k : ℤ, |2*α*(x : ℝ) - (2*(k : ℝ) + (tag : ℝ))| < 1/4

/-- Sum phases with different center parities lie in disjoint open half-circles. -/
theorem distinct_sums {α : ℝ} {i j k l : ℤ} {a b c d : ℕ}
    (ha : nearParity α i a) (hb : nearParity α j b)
    (hc : nearParity α k c) (hd : nearParity α l d)
    (tags : (i+j)%2 ≠ (k+l)%2) : a+b ≠ c+d := by
  rintro eqn
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  obtain ⟨z, hz⟩ := hd
  obtain ⟨hu₁, hu₂⟩ := abs_lt.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_lt.mp hv
  obtain ⟨hw₁, hw₂⟩ := abs_lt.mp hw
  obtain ⟨hz₁, hz₂⟩ := abs_lt.mp hz
  have scaled := congrArg (fun n : ℕ => 2*α*(n : ℝ)) eqn
  change 2*α*((a+b : ℕ) : ℝ) = 2*α*((c+d : ℕ) : ℝ) at scaled
  simp only [Nat.cast_add, mul_add] at scaled
  let e : ℤ := 2*(u+v-w-z) + (i+j-k-l)
  have bound : (-1 : ℝ) < (e : ℝ) ∧ (e : ℝ) < 1 := by
    dsimp only [e]
    push_cast
    constructor <;> linarith only [hu₁, hu₂, hv₁, hv₂, hw₁, hw₂, hz₁, hz₂, scaled]
  have hlo : (-1 : ℤ) < e := by exact_mod_cast bound.1
  have hhi : e < (1 : ℤ) := by exact_mod_cast bound.2
  dsimp only [e] at hlo hhi
  apply tags
  omega

/-- In these actual arcs only the two positive-difference and unordered-sum
tests remain for a union of two Sidon sets. -/
theorem sidon_union_iff {α : ℝ} {F T : Set ℕ} (hF : IsSidon F) (hT : IsSidon T)
    (old : ∀ a ∈ F, nearParity α 0 a) (tail : ∀ x ∈ T, nearParity α 1 x) :
    IsSidon (F ∪ T) ↔
      (∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ T, ∀ y ∈ T, a < b → x < y → b-a ≠ y-x) ∧
      (∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ T, ∀ y ∈ T, a+b ≠ x+y) := by
  have mixOld (f : ℕ) (hf : f ∈ F) (x : ℕ) (hx : x ∈ T)
      (a : ℕ) (ha : a ∈ F) (b : ℕ) (hb : b ∈ F) : f+x ≠ a+b :=
    distinct_sums (old _ hf) (tail _ hx) (old _ ha) (old _ hb) (by decide)
  apply W96SidonUnion.sidon_union_iff hF hT (fun a ha h => mixOld a ha a h a ha a ha rfl) mixOld
  intro f hf x hx y hy z hz
  exact distinct_sums (old _ hf) (tail _ hx) (tail _ hy) (tail _ hz) (by decide)

end W96QuarterArcs
