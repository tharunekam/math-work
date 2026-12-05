import FormalConjecturesUtil

/-! # Perfect difference sets obstruct amplification by disjoint affine images -/

namespace W69Affine

/-- If every positive gap occurs in `P`, then two disjoint translated dilates
of `P` cannot both lie in any Sidon set. The slopes may coincide. -/
theorem incompatible_dilates (P B : Set ℕ) (p q r s : ℕ) (hp : 0 < p) (hq : 0 < q)
    (cover : ∀ d : ℕ, 0 < d → ∃ a ∈ P, a + d ∈ P)
    (left_mem : ∀ a ∈ P, p * a + r ∈ B)
    (right_mem : ∀ b ∈ P, q * b + s ∈ B)
    (apart : ∀ a ∈ P, ∀ b ∈ P, p * a + r ≠ q * b + s) : ¬ IsSidon B := by
  intro hB
  obtain ⟨x, hx, hxq⟩ := cover q hq
  obtain ⟨y, hy, hyp⟩ := cover p hp
  have heq : (p * (x + q) + r) + (q * y + s) =
      (q * (y + p) + s) + (p * x + r) := by ring
  rcases hB _ (left_mem _ hxq) _ (right_mem _ hyp) _ (right_mem _ hy)
    _ (left_mem _ hx) heq with h | h
  · exact apart _ hxq _ hyp h.1
  · have hlt : p * x + r < p * (x + q) + r := by
      rw [Nat.mul_add]
      have hpq := Nat.mul_pos hp hq
      omega
    exact hlt.ne' h.1

end W69Affine
