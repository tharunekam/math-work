import Transport

/-! Exact compatibility test in sum and difference coordinates. The outer
rectangle of projected intervals loses which two sites can share owners.
These four half-plane bounds and the doubled modulus restore that data,
including the prime 2. -/
namespace JSP000550.CompatibleProjection
open Finset JSP550Transport

def InDiamond (n m k l s d : ℕ) : Prop :=
  2*n < s-d ∧ s-d ≤ 2*(n+k) ∧ 2*m < s+d ∧ s+d ≤ 2*(m+l)

/-- The exact inverse of sum/difference projection for a common prime power. -/
theorem primePower_common_iff_diamond {n m k l p e : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hs : n+k ≤ m) (hp : p.Prime) :
    p^e ∣ Nat.gcd (lcmInterval n k) (lcmInterval m l) ↔
      ∃ s d, InDiamond n m k l s d ∧ 2*p^e ∣ s-d ∧ 2*p^e ∣ s+d := by
  constructor
  · intro h
    obtain ⟨a, ha, hA, i, hi⟩ := (primePower_dvd_interval_iff n k p e hk hp).mp
      (h.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨b, hb, hB, j, hj⟩ := (primePower_dvd_interval_iff m l p e hl hp).mp
      (h.trans (Nat.gcd_dvd_right _ _))
    have d₁ : a+b-(b-a) = 2*a := by omega
    have d₂ : a+b+(b-a) = 2*b := by omega
    refine ⟨a+b,b-a,?_,?_,?_⟩
    · unfold InDiamond
      omega
    · exact ⟨i, by rw [d₁, hi, Nat.mul_assoc]⟩
    · exact ⟨j, by rw [d₂, hj, Nat.mul_assoc]⟩
  · rintro ⟨s,d,hd,⟨i,hi⟩,⟨j,hj⟩⟩
    rw [Nat.mul_assoc] at hi hj
    obtain ⟨d₁,d₂,d₃,d₄⟩ := hd
    apply Nat.dvd_gcd
    · exact (primePower_dvd_interval_iff n k p e hk hp).mpr
        ⟨p^e*i,by omega,by omega,i,rfl⟩
    · exact (primePower_dvd_interval_iff m l p e hl hp).mpr
        ⟨p^e*j,by omega,by omega,j,rfl⟩

end JSP000550.CompatibleProjection
#print axioms JSP000550.CompatibleProjection.primePower_common_iff_diamond
