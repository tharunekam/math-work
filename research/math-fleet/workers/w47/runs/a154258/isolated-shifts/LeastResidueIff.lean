module

public import PrimeClassPattern

public section
namespace A154258.Isolated

/-- A prescribed shift is the least possible prime shift arbitrarily far out in
a specified residual class if and only if the class is reduced. -/
theorem recurring_least_shift_iff_coprime (d M a : ℕ) (hM : 0 < M) :
    (∀ B : ℕ, ∃ p > B, p.Prime ∧ Odd p ∧ p ≡ a [MOD M] ∧
      ∀ q c : ℕ, q.Prime → q+c=p+d → d ≤ c) ↔ a.Coprime M := by
  constructor
  · intro h
    obtain ⟨p,hpB,hp,_,hpa,_⟩ := h M
    let g := a.gcd M
    have hgM : g ∣ M := Nat.gcd_dvd_right a M
    have hga : g ∣ a := Nat.gcd_dvd_left a M
    have hgp : g ∣ p := Nat.modEq_zero_iff_dvd.mp
      ((hpa.of_dvd hgM).trans (Nat.modEq_zero_iff_dvd.mpr hga))
    change g=1
    rcases (Nat.dvd_prime hp).mp hgp with h1 | heq
    · exact h1
    · have hle := Nat.le_of_dvd hM hgM
      omega
  · intro ha B
    obtain ⟨p,hpB,hp,ho,hpa,isol⟩ := isolated_primes_in_residue d B M a hM ha
    refine ⟨p,hpB,hp,ho,hpa,?_⟩
    intro q c hq heq
    by_contra! h
    have hfixed := isol q hq (by omega) (by omega)
    omega

end A154258.Isolated

#print axioms A154258.Isolated.recurring_least_shift_iff_coprime
