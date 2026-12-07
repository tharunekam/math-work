module
prelude
public import PrimeSquareGap
public import FiniteSunUpper

@[expose] public section
namespace SunA154258.PrimeSquareGap

/-- One prime square forces escape from an entire prescribed index rectangle
for every target in a prescribed initial segment above the square. -/
theorem simultaneous_index_escape
    (ap : ∀ (q a L : Nat), q≠0 → a.Coprime q →
      ∃ p, L<p ∧ Prime p ∧ p%q=a%q)
    (S T H L : Nat) :
    ∃ m, L<m ∧ Prime m ∧ ∀ h, h≤H → ∀ p s t, Prime p →
       p+FiniteUpper.value s+(FiniteUpper.value t)^2=m*m+h → S<s ∨ T<t := by
  let B := FiniteUpper.value S + (FiniteUpper.value T)^2 + H
  obtain ⟨m,large,hm,gap⟩ := unbounded ap B L
  refine ⟨m,large,hm,?_⟩
  intro h hh p s t hp sum
  by_cases hS : S<s
  · exact Or.inl hS
  by_cases hT : T<t
  · exact Or.inr hT
  have left := FiniteUpper.monotone (show s≤S by omega)
  have j := FiniteUpper.monotone (show t≤T by omega)
  have right := Nat.mul_le_mul j j
  rw [Nat.pow_two] at sum
  have value : B=FiniteUpper.value S + FiniteUpper.value T * FiniteUpper.value T + H := by
    simp only [B, Nat.pow_two]
  exact False.elim (gap p (by omega) (by omega) hp)

#print axioms simultaneous_index_escape
end SunA154258.PrimeSquareGap
