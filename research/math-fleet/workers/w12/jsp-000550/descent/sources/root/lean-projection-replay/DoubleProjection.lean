import Transport

/-! The common part of two interval LCMs is completely determined by
the gcds of pairs of entries. Consequently it divides both the sum and
the difference projections. The lengths need not agree and the two
original LCMs need not divide one another. -/

namespace JSP000550.DoubleProjection
open Finset JSP550Transport

/-- A universal property for the gcd of the two interval LCMs. -/
theorem common_dvd_iff_cross {n m k l L : ℕ} (hk : 0 < k) (hl : 0 < l) :
    Nat.gcd (lcmInterval n k) (lcmInterval m l) ∣ L ↔
      ∀ a ∈ Ioc n (n+k), ∀ b ∈ Ioc m (m+l), Nat.gcd a b ∣ L := by
  constructor
  · intro h a ha b hb
    have da : a ∣ lcmInterval n k := Finset.dvd_lcm (f := id) ha
    have db : b ∣ lcmInterval m l := Finset.dvd_lcm (f := id) hb
    exact (Nat.dvd_gcd ((Nat.gcd_dvd_left a b).trans da)
      ((Nat.gcd_dvd_right a b).trans db)).trans h
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hpe
    obtain ⟨a, ha, hak, hpa⟩ := (primePower_dvd_interval_iff n k p e hk hp).mp
      (hpe.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨b, hb, hbl, hpb⟩ := (primePower_dvd_interval_iff m l p e hl hp).mp
      (hpe.trans (Nat.gcd_dvd_right _ _))
    exact (Nat.dvd_gcd hpa hpb).trans (h a (mem_Ioc.mpr ⟨ha,hak⟩) b (mem_Ioc.mpr ⟨hb,hbl⟩))

/-- The projected difference and sum intervals both contain every shared
prime power, even when the original LCMs are unequal. -/
theorem common_dvd_double_projection {n m k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (sep : n+k ≤ m) :
    Nat.gcd (lcmInterval n k) (lcmInterval m l) ∣
      Nat.gcd (lcmInterval (m-n-k) (k+l-1)) (lcmInterval (m+n+1) (k+l-1)) := by
  apply (common_dvd_iff_cross hk hl).mpr
  intro a ha b hb
  obtain ⟨ha₁, ha₂⟩ := mem_Ioc.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_Ioc.mp hb
  have hd : b-a ∈ Ioc (m-n-k) ((m-n-k)+(k+l-1)) := mem_Ioc.mpr (by omega)
  have hs : a+b ∈ Ioc (m+n+1) ((m+n+1)+(k+l-1)) := mem_Ioc.mpr (by omega)
  exact Nat.dvd_gcd
    ((Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)).trans
      (Finset.dvd_lcm (f := id) hd))
    ((dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)).trans
      (Finset.dvd_lcm (f := id) hs))

end JSP000550.DoubleProjection

#print axioms JSP000550.DoubleProjection.common_dvd_iff_cross
#print axioms JSP000550.DoubleProjection.common_dvd_double_projection
