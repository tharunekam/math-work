import FormalConjectures.ErdosProblems.«41»

namespace Erdos41Difference

/-- The strictly positive differences represented by ordered points of A. -/
def PositiveDifferences (A : Set ℕ) : Set ℕ :=
  {d | ∃ a ∈ A, ∃ b ∈ A, a < b ∧ d = b - a}

/-- Three positive oriented intervals can satisfy an additive equation of lengths
in a B₃ set precisely when the short intervals concatenate to the long one. -/
theorem intervals_concatenate {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {a b c e u v : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (he : e ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (hab : a < b) (hce : c < e) (huv : u < v)
    (hs : (b - a) + (e - c) = v - u) :
    (a = u ∧ b = c ∧ e = v) ∨ (c = u ∧ e = a ∧ b = v) := by
  let P : Multiset ℕ := b ::ₘ e ::ₘ {u}
  let Q : Multiset ℕ := a ::ₘ c ::ₘ {v}
  have heq : P = Q := hA P Q (by
    intro t ht
    simp only [P, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption) (by
    intro t ht
    simp only [Q, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption) (by simp [P]) (by simp [Q]) (by
    simp [P, Q]
    omega)
  have hbQ : b ∈ Q := by rw [← heq]; simp [P]
  have heQ : e ∈ Q := by rw [← heq]; simp [P]
  have huQ : u ∈ Q := by rw [← heq]; simp [P]
  simp only [Q, Multiset.mem_cons, Multiset.mem_singleton] at hbQ heQ huQ
  omega

/-- This description uses the full positive difference set, so its witnesses
are initially allowed arbitrarily far from the fixed endpoints. -/
theorem splits_of_difference_iff {A : Set ℕ} (hA : Erdos41.NtupleCondition A 3)
    {u v p q : ℕ} (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
    (p ∈ PositiveDifferences A ∧ q ∈ PositiveDifferences A ∧ p + q = v - u) ↔
    ∃ w ∈ A, u < w ∧ w < v ∧
      ((p = w - u ∧ q = v - w) ∨ (q = w - u ∧ p = v - w)) := by
  constructor
  · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, ⟨c, hc, e, he, hce, rfl⟩, hs⟩
    rcases intervals_concatenate hA ha hb hc he hu hv hab hce huv hs with
      ⟨hau, hbc, hev⟩ | ⟨hcu, hea, hbv⟩
    · exact ⟨b, hb, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨e, he, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨w, hw, huw, hwv, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨u, hu, w, hw, huw, rfl⟩, ⟨w, hw, v, hv, hwv, rfl⟩, by omega⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨w, hw, v, hv, hwv, rfl⟩, ⟨u, hu, w, hw, huw, rfl⟩, by omega⟩

#print axioms intervals_concatenate
#print axioms splits_of_difference_iff

end Erdos41Difference
