import OneColorSelection

namespace Erdos77PrioritySelection

variable {I V : Type*}

def Wins (R : I → Finset V) (rank : V → ℝ) (p : V) : Prop :=
  ∃ i, p ∈ R i ∧ ∀ q ∈ R i, q ≠ p → rank p < rank q

theorem wins_hits (R : I → Finset V) (rank : V → ℝ) (pick : I → V)
    (hmem : ∀ i, pick i ∈ R i)
    (hmin : ∀ i, ∀ q ∈ R i, q ≠ pick i → rank (pick i) < rank q)
    (i : I) : ∃ p ∈ R i, Wins R rank p := by
  exact ⟨pick i, hmem i, i, hmem i, hmin i⟩

theorem wins_outside (R : I → Finset V) (rank : V → ℝ) (B : Finset V)
    (hlinear : ∀ i, ∀ p ∈ B, ∀ q ∈ B, p ∈ R i → q ∈ R i → p = q)
    {p : V} (hp : p ∈ B) :
    Wins R rank p ↔
      ∃ i, p ∈ R i ∧ ∀ q ∈ R i, q ∉ B → rank p < rank q := by
  constructor
  · rintro ⟨i, hi, hw⟩
    refine ⟨i, hi, ?_⟩
    intro q hq hnot
    apply hw q hq
    intro he
    exact hnot (he.symm ▸ hp)
  · rintro ⟨i, hi, hw⟩
    refine ⟨i, hi, ?_⟩
    intro q hq hne
    apply hw q hq
    intro hqB
    exact hne (hlinear i p hp q hqB hi hq).symm

theorem wins_agree (R : I → Finset V) (rank rank' : V → ℝ) (B : Finset V)
    (hlinear : ∀ i, ∀ p ∈ B, ∀ q ∈ B, p ∈ R i → q ∈ R i → p = q)
    {p : V} (hp : p ∈ B) (hpoint : rank p = rank' p)
    (hout : ∀ q, q ∉ B → rank q = rank' q) :
    Wins R rank p ↔ Wins R rank' p := by
  rw [wins_outside R rank B hlinear hp, wins_outside R rank' B hlinear hp]
  constructor
  · rintro ⟨i, hi, hw⟩
    refine ⟨i, hi, ?_⟩
    intro q hq hnot
    rw [← hpoint, ← hout q hnot]
    exact hw q hq hnot
  · rintro ⟨i, hi, hw⟩
    refine ⟨i, hi, ?_⟩
    intro q hq hnot
    rw [hpoint, hout q hnot]
    exact hw q hq hnot

end Erdos77PrioritySelection

#print axioms Erdos77PrioritySelection.wins_hits
#print axioms Erdos77PrioritySelection.wins_outside
#print axioms Erdos77PrioritySelection.wins_agree
