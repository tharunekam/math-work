import MathFleet.W406.ZeroTransportCore

/-! Use the original Mathlib soundness proof with the archived pure-Init zero certificates. -/
namespace MathFleet.W114.ZeroThree

abbrev compositeTest := OriginalZeroThree.compositeTest

theorem compositeTest_sound {q : ℕ} (checked : compositeTest q = true) : ¬ q.Prime :=
  OriginalZeroThree.compositeTest_sound checked

abbrev certExponent := OriginalZeroThree.certExponent

theorem certExponent_sound {z : ℕ} (lower : 44 ≤ z) (k : Fin (certExponent z)) :
    2 ^ k.val - 1 < z ∨ ¬ (2 ^ k.val - 1).Prime :=
  OriginalZeroThree.certExponent_sound lower k

abbrev reconstructedGreedy := OriginalZeroThree.reconstructedGreedy

theorem derive_of_valid {l b D : ℕ} {xs : List ℕ}
    (distinct : xs.Nodup)
    (bounds : ∀ x ∈ xs, 1 < x ∧ x ≤ b)
    (proof : Valid l b D xs) :
    MathFleet.W114.Derives l b 0 D xs.toFinset :=
  OriginalZeroThree.derive_of_valid distinct bounds
    (MathFleet.W406.ZeroTransport.valid_to_original proof)

end MathFleet.W114.ZeroThree
