prelude
import GuardedDigits
import CyclicCover

namespace Fleet687.PackedRows
open Fleet687.Weighted

def guardedCyclicOK (k full : Nat) (spec : Spec) (phase samples caps : Profile) : Bool :=
  let b := 2^(k+1)
  decide (
    (∀ s ∈ samples, (1 ≤ s.1 ∧ s.1 ≤ spec.length) ∧ ∀ z ∈ phase, s.1 % z.1 ≠ z.2) ∧
    (∀ p ∈ spec.primes, (∃ z ∈ phase, z.1 = p) ∨ (∃ c ∈ caps, c.1 = p)) ∧
    full = encoded b 0 samples ∧
    (∀ c ∈ caps, 0 < c.1 ∧ guardedDigits k c.2 c.1 (full % (b^c.1-1)) = true) ∧
    weight caps < weight samples ∧ weight samples + 1 < b)

theorem leaf_of_guarded_cyclic {k full : Nat} {spec : Spec} (phase samples caps : Profile)
    (checked : guardedCyclicOK k full spec phase samples caps = true) :
    LeafOK spec phase samples caps = true := by
  obtain ⟨sites, primes, encoding, rows, gap, small⟩ := of_decide_eq_true checked
  apply leaf_of_cyclic (b := 2^(k+1)) (full := full)
  apply decide_eq_true
  refine ⟨sites, primes, encoding, ?_, gap, small⟩
  intro c hc
  obtain ⟨pos, ok⟩ := rows c hc
  exact ⟨pos, bounded_of_guarded _ _ _ _ ok⟩

#print axioms leaf_of_guarded_cyclic
end Fleet687.PackedRows
