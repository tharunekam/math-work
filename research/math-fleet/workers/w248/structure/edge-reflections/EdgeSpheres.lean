prelude
import Init.Omega

namespace MO515077.EdgeSpheres

/-- A sphere sequence increases weakly to a vertex radius and then decreases weakly. -/
def Peak (a : Nat → Nat) (m : Nat) : Prop :=
  (∀ i, i < m → a i ≤ a (i+1)) ∧ (∀ i, m ≤ i → a (i+1) ≤ a i)

/-- On an even Cayley graph each edge orbit contributes at two consecutive radii. -/
def vertexSum (q : Nat → Nat) : Nat → Nat
  | 0 => q 0
  | i+1 => q (i+1) + q i

theorem fold_peak {q : Nat → Nat} {m : Nat} (h : Peak q m) :
    Peak (vertexSum q) m ∨ Peak (vertexSum q) (m+1) := by
  have rise (i : Nat) (hi : i < m) : vertexSum q i ≤ vertexSum q (i+1) := by
    cases i with
    | zero => simp [vertexSum]
    | succ i =>
      have h₁ := h.1 i (by omega)
      have h₂ := h.1 (i+1) hi
      simp only [vertexSum]
      omega
  have fall (i : Nat) (hi : m < i) : vertexSum q (i+1) ≤ vertexSum q i := by
    cases i with
    | zero => omega
    | succ i =>
      have h₁ := h.2 i (by omega)
      have h₂ := h.2 (i+1) (by omega)
      simp only [vertexSum]
      omega
  by_cases middle : vertexSum q m ≤ vertexSum q (m+1)
  · right
    constructor
    · intro i hi
      by_cases eq : i=m
      · simpa only [eq] using middle
      · exact rise i (by omega)
    · intro i hi
      exact fall i (by omega)
  · left
    constructor
    · exact rise
    · intro i hi
      by_cases eq : i=m
      · subst i
        omega
      · exact fall i (by omega)

/-- Once two occupied counts have strictly decreased, later occupied counts cannot rebound. -/
def NoOccupiedRebound (a : Nat → Nat) : Prop :=
  ∀ i j k, i < j → j < k → 0 < a j → a j < a i → a k ≤ a j

theorem interior_tail {q h a : Nat → Nat} {r : Nat}
    (even : ∀ i, a (2*i) = q i + h i) (odd : ∀ i, a (2*i+1) = q i)
    (flat : NoOccupiedRebound a) (hq : 0 < q r) (hh : 0 < h r) :
    ∀ k, r < k → q k + q (k-1) + h k ≤ 2*q r := by
  have future (i : Nat) (hi : 2*r+1 < i) : a i ≤ q r := by
    have e := even r
    have o := odd r
    have drop := flat (2*r) (2*r+1) i (by omega) hi (by omega) (by omega)
    omega
  intro k hk
  have high := future (2*k) (by omega)
  rw [even k] at high
  have low : q (k-1) ≤ q r := by
    by_cases eq : k-1=r
    · simp [eq]
    · have t := future (2*(k-1)+1) (by omega)
      rwa [odd (k-1)] at t
  omega

#print axioms fold_peak
#print axioms interior_tail

end MO515077.EdgeSpheres
