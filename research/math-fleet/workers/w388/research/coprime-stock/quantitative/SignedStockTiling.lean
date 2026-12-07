import SignedStock157
import SignedTilingCore

/-! A minimum stock of coprime sites on all translates, at the previously
verified logarithmically improved Jacobsthal scale. The quantitative analytic
inputs and the numeric surplus come from the cited donor chain. -/
namespace W388ScaledStock
open Filter GainVariable687 Transfert687 JacobsthalExtension687
open W388SignedStock W388SignedTiling
open scoped Topology

theorem arbitrary_windows_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      (P.card:ℝ) ≤ (x:ℝ)/Real.log x → ∀ (a : ℕ → ℕ) (t H : ℕ),
      ((H / length ((157/1000:ℝ)/2) x : ℕ):ℝ) * (C * stockUnit ((157/1000:ℝ)/2) x) ≤
        ((sites P a t H).card : ℝ) := by
  obtain ⟨C, pos, stock⟩ := signed_157
  refine ⟨C,pos,?_⟩
  filter_upwards [stock] with x previous
  intro P primes small a t H
  apply stock_window
  intro u
  rw [translate_card P (fun p hp => (primes p hp).pos)]
  exact previous P primes small (shifted a u)

theorem primorial_windows_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (a : ℕ → ℕ) (t H : ℕ),
      ((H / length ((157/1000:ℝ)/2) x : ℕ):ℝ) * (C * stockUnit ((157/1000:ℝ)/2) x) ≤
        ((sites x.primesLE a t H).card : ℝ) := by
  obtain ⟨C, pos, stock⟩ := primorial_157
  refine ⟨C,pos,?_⟩
  filter_upwards [stock] with x previous
  intro a t H
  apply stock_window
  intro u
  rw [translate_card x.primesLE (fun p hp => (Nat.mem_primesLE.mp hp).2.pos)]
  exact previous (shifted a u)

theorem coprime_windows_157 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ (n : ℕ), n ≠ 0 →
      (n.primeFactors.card:ℝ) ≤ (x:ℝ)/Real.log x → ∀ t H : ℕ,
      ((H / length ((157/1000:ℝ)/2) x : ℕ):ℝ) * (C * stockUnit ((157/1000:ℝ)/2) x) ≤
        ((units n t H).card : ℝ) := by
  obtain ⟨C,pos,stock⟩ := arbitrary_windows_157
  refine ⟨C,pos,?_⟩
  filter_upwards [stock] with x previous
  intro n hn small t H
  rw [← zero_rows hn]
  exact previous n.primeFactors (fun _ hp => (Nat.mem_primeFactors.mp hp).1)
    small (fun _ => 0) t H

#print axioms coprime_windows_157
#print axioms arbitrary_windows_157
#print axioms primorial_windows_157
end W388ScaledStock
