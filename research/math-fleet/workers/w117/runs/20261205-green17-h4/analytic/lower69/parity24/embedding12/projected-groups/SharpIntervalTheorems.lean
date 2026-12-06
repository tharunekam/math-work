import SharpIntervalMeaning
import ProofExternalWidth84
import ProofExternalWidth93
import ProofExternalWidth115
import ProofExternalWidth124

/-! The four exact thresholds on the original pure arithmetic progressions. -/
namespace Green17FirstZero.SharpInterval
theorem universal_thresholds (n : Nat) :
    (Forces 6 n ↔ 84≤n) ∧ (Forces 7 n ↔ 93≤n) ∧ (Forces 9 n ↔ 115≤n) ∧ (Forces 10 n ↔ 124≤n) :=
  ⟨threshold84 Green17FirstZero.External.ExternalWidth84.checked n,
   threshold93 Green17FirstZero.External.ExternalWidth93.checked n,
   threshold115 Green17FirstZero.External.ExternalWidth115.checked n,
   threshold124 Green17FirstZero.External.ExternalWidth124.checked n⟩
#print axioms universal_thresholds
end Green17FirstZero.SharpInterval
