prelude
import Init.Data.Nat.Lcm
import ThreeOrbitSizes

namespace A154258.ThirdFactor

private def pairAfter (x y z : Nat) : Prop :=
  Allowed (y / Nat.gcd x y) (z / Nat.gcd x z) ∨ Allowed (z / Nat.gcd x z) (y / Nat.gcd x y)

private instance (d e : Nat) : Decidable (Allowed d e) := by
  unfold Allowed
  infer_instance

private instance (x y z : Nat) : Decidable (pairAfter x y z) := by
  unfold pairAfter
  infer_instance

/-- The orbit arithmetic conditions for three sorted sizes, including the
two-orbit constraint obtained by preserving each of the three in turn. -/
def AdmissibleTriple (a b c : Nat) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a*b*c ≤ 2*(a*b+a*c+b*c) ∧
  pairAfter a b c ∧ pairAfter b a c ∧ pairAfter c a b

private instance (a b c : Nat) : Decidable (AdmissibleTriple a b c) := by
  unfold AdmissibleTriple
  infer_instance

/-- Exactly the multiples of 360 are common multiples for all arithmetically
admissible triples. The witnesses forcing 8, 9 and 5 satisfy all three
pair constraints, including the two unused in the sufficient direction. -/
theorem common_multiplier_iff (m : Nat) :
    (∀ a b c, AdmissibleTriple a b c → a ∣ m ∧ b ∣ m ∧ c ∣ m) ↔ 360 ∣ m := by
  constructor
  · intro h
    have h₈ := (h 2 8 8 (by decide)).2.2
    have h₉ := (h 3 9 9 (by decide)).2.2
    have h₅ := (h 5 5 5 (by decide)).1
    exact Nat.lcm_dvd (Nat.lcm_dvd h₈ h₉) h₅
  · intro hm a b c h
    obtain ⟨ha, hab, hbc, hu, hpair, _⟩ := h
    have hd := three_orbit_sizes_dvd a b c ha hab hbc hu hpair
    exact ⟨Nat.dvd_trans hd.1 hm, Nat.dvd_trans hd.2.1 hm, Nat.dvd_trans hd.2.2 hm⟩

end A154258.ThirdFactor

#print axioms A154258.ThirdFactor.common_multiplier_iff
