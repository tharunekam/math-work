import Repeated41TailMixedRootOrderD20

namespace Repeated41TailTwoPrimitivePrimesD20

open Repeated41TailMixedCofactorsD20 Repeated41Tail1913Structure Repeated41TailRows
open Repeated41TailWingArithmeticD20 Repeated41TailMixedRootOrderD20

set_option exponentiation.threshold 7100000
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private def inherited : ℕ := (4 ^ 2657 + 1) * (4 ^ 2659 + 1)

private theorem clean :
    Nat.Coprime newLeft newRight ∧ Nat.Coprime newLeft inherited ∧ Nat.Coprime newRight inherited ∧
    Nat.Coprime newLeft (Nat.factorial 15) ∧ Nat.Coprime newRight (Nat.factorial 15) := by
  decide +kernel

/-- A prime of the specified mixed quotient that belongs to neither smaller component. -/
def PrimitivePrime (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ p ∣ 4 ^ index + 1 ∧
    (¬p ∣ 4 ^ 2657 + 1) ∧ (¬p ∣ 4 ^ 2659 + 1) ∧ 4 * index ∣ p - 1 ∧ 14158185853 ≤ p

private theorem min_primitive {ordinary : ℕ → Prop} {u n : ℕ} (laws : Laws u ordinary)
    (supports : index ∣ u) (big : 1 < n) (factor : n ∣ 4 ^ index + 1)
    (old : Nat.Coprime n inherited) (small : Nat.Coprime n (Nat.factorial 15)) :
    ordinary n.minFac ∧ PrimitivePrime n.minFac n := by
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have dn : p ∣ n := Nat.minFac_dvd n
  have large : 15 < p := by
    by_contra! low
    have h := Nat.dvd_gcd dn (Nat.dvd_factorial prime.pos low)
    rw [show Nat.gcd n (Nat.factorial 15) = 1 from small] at h
    exact prime.not_dvd_one h
  have noOld : ¬p ∣ inherited := by
    intro z
    have h := Nat.dvd_gcd dn z
    rw [show Nat.gcd n inherited = 1 from old] at h
    exact prime.not_dvd_one h
  have noLeft : ¬p ∣ 4 ^ 2657 + 1 := fun h => noOld (dvd_mul_of_dvd_left h _)
  have noRight : ¬p ∣ 4 ^ 2659 + 1 := fun h => noOld (dvd_mul_of_dvd_right h _)
  have full := dvd_trans dn factor
  have cutoff := primitive_lower_bound prime large full noLeft noRight
  have out : p ∉ anchors := by
    intro ha
    have allSmall : anchors.all (fun q => decide (q ≤ 8191)) = true := by decide
    have bounded : p ≤ 8191 := of_decide_eq_true (List.all_eq_true.mp allSmall p ha)
    omega
  have support := laws.seed p ⟨⟨prime.two_le, fun _ h => (Nat.dvd_prime prime).mp h⟩, out⟩
    (Repeated41TailOddMultiplier.lift full supports laws.odd)
  have step := ((mixed_root_or_progression prime large full).resolve_left noLeft).resolve_left noRight
  exact ⟨support, prime, dn, full, noLeft, noRight, step, cutoff⟩

/-- At the product index the two primitive quotients contribute different ordinary primes,
each at least 14,158,185,853 and congruent to one modulo 28,259,852. -/
theorem two_large_primitive {ordinary : ℕ → Prop} {u : ℕ} (laws : Laws u ordinary)
    (h57 : 2657 ∣ u) (h59 : 2659 ∣ u) :
    ∃ p q : ℕ, p ≠ q ∧ ordinary p ∧ ordinary q ∧ PrimitivePrime p newLeft ∧ PrimitivePrime q newRight := by
  have hi : index ∣ u := (by decide : Nat.Coprime 2657 2659).mul_dvd_of_dvd_of_dvd h57 h59
  have left : newLeft ∣ 4 ^ index + 1 := by
    rw [← cross_wings.2.2.2, ← divisions.1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left newLeft baseLeft) 5) _
  have right : newRight ∣ 4 ^ index + 1 := by
    rw [← cross_wings.2.2.2, ← divisions.2]
    exact dvd_mul_of_dvd_right (dvd_mul_left newRight baseRight) _
  obtain ⟨separate, lOld, rOld, lSmall, rSmall⟩ := clean
  obtain ⟨hoL, lPrime⟩ := min_primitive laws hi primitive_parts.1 left lOld lSmall
  obtain ⟨hoR, rPrime⟩ := min_primitive laws hi primitive_parts.2.1 right rOld rSmall
  refine ⟨newLeft.minFac, newRight.minFac, ?_, hoL, hoR, lPrime, rPrime⟩
  intro eq
  have right_dvd : newLeft.minFac ∣ newRight := eq ▸ Nat.minFac_dvd newRight
  have h := Nat.dvd_gcd (Nat.minFac_dvd newLeft) right_dvd
  rw [show Nat.gcd newLeft newRight = 1 from separate] at h
  exact lPrime.1.not_dvd_one h

#print axioms two_large_primitive
end Repeated41TailTwoPrimitivePrimesD20
