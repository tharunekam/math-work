import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13SquareClassPredecessor

/-- Copied pairing argument from checked W13 ShiftCertificate, specialized to all divisors of d. -/
theorem paired {m d : ℕ} (hd : d ∣ m) (hs : d ^ 2 < m) :
    2 * d.divisors.card ≤ m.divisors.card := by
  have hm : m ≠ 0 := by omega
  let s := d.divisors
  have hdiv : ∀ a ∈ s, a ∣ m := by
    intro a ha
    exact ((Nat.mem_divisors.mp ha).1).trans hd
  have hbound : ∀ a ∈ s, a ≤ d := by
    intro a ha
    have h := Nat.mem_divisors.mp ha
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1
  have hdis : Disjoint s (s.image fun a => m / a) := by
    apply Finset.disjoint_left.mpr
    intro a ha hcomp
    rcases Finset.mem_image.mp hcomp with ⟨b, hb, rfl⟩
    have hlarge : d < m / b := by
      apply (Nat.lt_div_iff_mul_lt' (hdiv b hb) d).mpr
      calc
        b * d ≤ d * d := Nat.mul_le_mul_right d (hbound b hb)
        _ < m := by simpa [pow_two] using hs
    exact (Nat.not_le_of_gt hlarge) (hbound (m / b) ha)
  have hsub : s ∪ s.image (fun a => m / a) ⊆ m.divisors := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Nat.mem_divisors.mpr ⟨hdiv a ha, hm⟩
    · rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hdiv b hb), hm⟩
  have hc : (s.image fun a => m / a).card = s.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact (Nat.div_eq_iff_eq_of_dvd_dvd hm (hdiv a ha) (hdiv b hb)).mp hab
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hc] at h
  change 2 * s.card ≤ m.divisors.card
  omega

/-- Two separate coprime factor groups double the paired bound, rather than counting the same complements. -/
theorem fourfold {u v d e : ℕ} (h : u.Coprime v) (hd : d ∣ u) (he : e ∣ v)
    (hs : d ^ 2 < u) (ht : e ^ 2 < v) :
    4 * (d * e).divisors.card ≤ (u * v).divisors.card := by
  have hde : d.Coprime e := (h.of_dvd_left hd).of_dvd_right he
  rw [hde.card_divisors_mul, h.card_divisors_mul]
  have h1 := paired hd hs
  have h2 := paired he ht
  calc
    4 * (d.divisors.card * e.divisors.card) =
        (2 * d.divisors.card) * (2 * e.divisors.card) := by ring
    _ ≤ u.divisors.card * v.divisors.card := Nat.mul_le_mul h1 h2

/-- Difference of squares, with truncated subtraction justified explicitly. -/
theorem factor_shift (q s k : ℕ) (hs : 1 ≤ s) :
    q * s^2 + k - (k + q) = q * (s-1) * (s+1) := by
  have h : s - 1 + 1 = s := by omega
  have h' : q * (s-1) * (s+1) + q = q * s^2 := by nlinarith [congrArg (fun x : ℕ => q*x*(s+1)) h]
  omega

/-- Score obstruction given the factor split and exact product. -/
theorem predecessor_excess {n j r u v d e : ℕ}
    (hr : r + r.divisors.card = n+2) (hj : j < n) (hbefore : n-j < r)
    (hm : n-j = u*v) (hc : u.Coprime v) (hd : d ∣ u) (he : e ∣ v)
    (hs : d^2 < u) (ht : e^2 < v) (hbudget : j+2 < 4*(d*e).divisors.card) :
    r + r.divisors.card < n-j + (n-j).divisors.card := by
  have h := fourfold hc hd he hs ht
  rw [← hm] at h
  omega

-- Finite numeric CRT witnesses; these are not a primality or divisor-count computation.
theorem residue_witnesses :
    479272857033372769507902521760 % 360360 = 0 ∧
    479272857033372769507902521760 % 17 = 14 ∧
    479272857033372769507902521760 % 64 = 32 ∧
    (147200 * 888944045915625333958418183359^2 + 160 : ℕ) %
      1070963477844513815693670739200 = 479272857033372769507902521760 ∧
    (3277860245895384687903 : ℕ) ^ 2 <
      80 * 134304597402943304428345281065630910407359 - 1 := by decide

#print axioms paired
#print axioms fourfold
#print axioms factor_shift
#print axioms predecessor_excess
#print axioms residue_witnesses
end W13SquareClassPredecessor
