prelude
import FleetHelpers.IntegerBoxCertificate

namespace FleetHelpers.TenHoleSubsetCertificate
open WordSampling IntegerBoxCertificate

structure Row where
  mask : Nat
  upper : Bool
  multiplier : Nat
  bound : Int

/-- The coefficient is the signed inclusion of a triple in the row's subset. -/
def entry (r : Row) (triple : Nat) : Int :=
  if triple &&& r.mask = triple then (if r.upper then 1 else -1) else 0

def weight (r : Row) : Int := (r.multiplier : Int)

def separates (rows : List Row) (triples : List Nat) : Prop :=
  total rows (fun r => weight r * r.bound) <
    total triples (fun t => negativePart (total rows (fun r => weight r * entry r t)))

instance (rows : List Row) (triples : List Nat) : Decidable (separates rows triples) :=
  inferInstanceAs (Decidable (_ < (_ : Int)))

theorem impossible (rows : List Row) (triples : List Nat) (sep : separates rows triples)
    (denominator : Int) (hd : 0 < denominator) (value : Nat → Int)
    (box : ∀ t, t ∈ triples → 0 ≤ value t ∧ value t ≤ denominator)
    (bounds : ∀ r, r ∈ rows →
      total triples (fun t => entry r t * value t) ≤ denominator * r.bound) : False :=
  IntegerBoxCertificate.excludes rows triples entry weight Row.bound sep
    (fun r _ => Int.natCast_nonneg r.multiplier) denominator hd value box bounds

end FleetHelpers.TenHoleSubsetCertificate
