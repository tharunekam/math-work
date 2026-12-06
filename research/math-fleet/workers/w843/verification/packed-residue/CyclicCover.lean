prelude
import PackedCover
import PackedCyclic

namespace Fleet687.PackedRows
open Fleet687.Weighted

/-- A single encoding of the site list suffices for every prime in the certificate. -/
def cyclicOK (b full : Nat) (spec : Spec) (phase samples caps : Profile) : Bool :=
  decide (
    (∀ s ∈ samples, (1 ≤ s.1 ∧ s.1 ≤ spec.length) ∧ ∀ z ∈ phase, s.1 % z.1 ≠ z.2) ∧
    (∀ p ∈ spec.primes, (∃ z ∈ phase, z.1 = p) ∨ (∃ c ∈ caps, c.1 = p)) ∧
    full = encoded b 0 samples ∧
    (∀ c ∈ caps, 0 < c.1 ∧ boundedDigits b c.2 c.1 (full % (b^c.1 - 1)) = true) ∧
    weight caps < weight samples ∧ weight samples + 1 < b)

/-- The cyclic modular certificate verifies the original definition of a valid leaf. -/
theorem leaf_of_cyclic {b full : Nat} {spec : Spec} (phase samples caps : Profile)
    (checked : cyclicOK b full spec phase samples caps = true) : LeafOK spec phase samples caps = true := by
  obtain ⟨sites, primeCover, encoding, rows, gap, small⟩ := of_decide_eq_true checked
  apply leaf_of_packed_at (b := b)
  apply decide_eq_true
  refine ⟨sites, primeCover, ?_, gap, by omega⟩
  intro c hc
  obtain ⟨pos, bounds⟩ := rows c hc
  exact ⟨pos, by simpa only [encoding, cyclic_eq_encoded b c.1 samples small pos] using bounds⟩

#print axioms leaf_of_cyclic
end Fleet687.PackedRows
