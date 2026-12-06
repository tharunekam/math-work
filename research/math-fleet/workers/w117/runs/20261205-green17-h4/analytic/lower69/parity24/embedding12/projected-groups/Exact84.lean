import SharpIntervalMeaning
import ProofExternalWidth84

/-! Six red points are forced on an AP-safe interval precisely at lengths 84 and higher. -/
namespace Green17FirstZero.SharpInterval

theorem exact_six_interval (n : Nat) : Forces 6 n ↔ 84≤n :=
  threshold84 Green17FirstZero.External.ExternalWidth84.checked n

#print axioms exact_six_interval
end Green17FirstZero.SharpInterval
