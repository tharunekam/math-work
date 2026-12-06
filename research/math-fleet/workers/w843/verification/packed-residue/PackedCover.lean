prelude
import PackedRows
import WeightedCover
namespace Fleet687.PackedRows
open Fleet687.Weighted
/-- Certify every remaining prime using the base-65536 packed residue masses. -/
def packedOK (spec : Spec) (phase samples caps : Profile) : Bool :=
  decide (
    (∀ s ∈ samples, (1 ≤ s.1 ∧ s.1 ≤ spec.length) ∧ ∀ z ∈ phase, s.1 % z.1 ≠ z.2) ∧
    (∀ p ∈ spec.primes, (∃ z ∈ phase, z.1 = p) ∨ (∃ c ∈ caps, c.1 = p)) ∧
    (∀ c ∈ caps, 0 < c.1 ∧ boundedDigits 65536 c.2 c.1 (encoded 65536 c.1 samples) = true) ∧
    weight caps < weight samples ∧ weight samples < 65536)

/-- The packed integer test implies the unmodified residue-wise certificate. -/
theorem leaf_of_packed {spec : Spec} (phase samples caps : Profile)
    (checked : packedOK spec phase samples caps = true) : LeafOK spec phase samples caps = true := by
  obtain ⟨sites, primeCover, rows, gap, small⟩ := of_decide_eq_true checked
  apply decide_eq_true
  refine ⟨sites, primeCover, ?_, ?_⟩
  · intro c hc
    obtain ⟨pos, bounded⟩ := rows c hc
    refine ⟨pos, ?_⟩
    intro r hr
    calc
      _ = mass samples c.1 r := by
        clear checked sites primeCover rows gap small hc pos bounded hr
        induction samples with
        | nil => rfl
        | cons s ss ih =>
          exact congrArg (fun n => (if s.1 % c.1 = r then s.2 else 0) + n) ih
      _ ≤ c.2 := mass_le_of_bounded_digits 65536 c.2 c.1 samples small bounded r (List.mem_range.mp hr)
  · calc
      _ = weight caps := by
        clear checked sites primeCover rows gap small
        induction caps with
        | nil => rfl
        | cons c cs ih => exact congrArg (c.2 + ·) ih
      _ < weight samples := gap
      _ = _ := by
        clear checked sites primeCover rows gap small
        induction samples with
        | nil => rfl
        | cons s ss ih => exact congrArg (s.2 + ·) ih

#print axioms leaf_of_packed
end Fleet687.PackedRows
