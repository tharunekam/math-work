module

public import FiniteRankCertificate
public import LargeQuotientRanks
public import LowRankEighteen

public section

namespace Erdos552.QuotientSpectrum

private theorem small_even_square (n : Nat) (lo : 20 ≤ n) (hi : n ≤ 74)
    (even : n%2=0) (square : SquareDegree n) : n=36 ∨ n=64 := by
  obtain ⟨a,h⟩ := square
  have bound : a < 9 := by
    by_cases big : 9 ≤ a
    · have sq := Nat.mul_le_mul big big
      omega
    · omega
  have table : ∀ z : Fin 9, 20 ≤ z.val*z.val → z.val*z.val ≤ 74 →
      (z.val*z.val)%2=0 → z.val*z.val=36 ∨ z.val*z.val=64 := by decide
  rw [h] at lo hi even ⊢
  exact table ⟨a,bound⟩ lo hi even

/-- Uniform conclusion of the exterior and three-rank necessary conditions
for a two-exterior family of odd common-neighbor-leave four-cycles. The
integer argument establishes this bound for every even quotient degree. -/
theorem quotient_degree_le_eighteen (q p s r₀ r₁ r₂ : Nat) (even : q%2=0)
    (exterior : ExteriorBound q s)
    (column : ∀ t, s ≤ t → t*(q*q+q+1) ≤ 4*(t-4)*p)
    (order : p ≤ q*(q+1)/2+1)
    (tr₀ : q*q+q+1 ≤ r₀*q+p)
    (conj₀ : SquareDegree q ∨ (p-q-1)^2 ≤ r₀*(r₀*q+p-(q*q+q+1)))
    (tr₁ : 3*p ≤ r₁*(q+4))
    (conj₁ : SquareDegree (q+4) ∨ p^2 ≤ r₁*(r₁*(q+4)-3*p))
    (tr₂ : 2*p ≤ r₂*(q+2))
    (conj₂ : ¬ SquareDegree (q+2) → r₂%2=0)
    (dimension : 1+r₀+r₁+r₂ ≤ s) : q ≤ 18 := by
  by_cases small : q ≤ 18
  · exact small
  · exfalso
    by_cases large : 72 ≤ q
    · exact large_rank_exclusion q p s r₀ r₁ large even exterior.1 exterior.2 column tr₀ conj₀ tr₁ conj₁ (by omega)
    · have lo : 20 ≤ q := by omega
      have hi : q ≤ 70 := by omega
      apply finite_rank_exclusion q p s r₀ r₁ r₂ lo hi even exterior column order
      · refine ⟨tr₀, ?_⟩
        rcases conj₀ with sq | cay
        · rcases small_even_square q lo (by omega) even sq with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr cay)
      · refine ⟨tr₁, ?_⟩
        rcases conj₁ with sq | cay
        · rcases small_even_square (q+4) (by omega) (by omega) (by omega) sq with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr cay)
      · exact tr₂
      · intro twenty
        apply conj₂
        intro square
        have split := small_even_square (q+2) (by omega) (by omega) (by omega) square
        omega
      · exact dimension

private theorem not_square_between (n : Nat) (lo : 16 < n) (hi : n < 25) : ¬ SquareDegree n := by
  rintro ⟨a,h⟩
  by_cases small : a ≤ 4
  · have sq := Nat.mul_le_mul small small
    omega
  · have large : 5 ≤ a := by omega
    have sq := Nat.mul_le_mul large large
    omega

/-- Counting exterior pairs that already have a core common neighbor also
excludes the remaining quotient degree 18. -/
theorem quotient_degree_le_sixteen (q p s r₀ r₁ r₂ : Nat) (even : q%2=0)
    (cap : s ≤ 6*q+9) (pairs : ExteriorPairBound q p s)
    (column : ∀ t, s ≤ t → t*(q*q+q+1) ≤ 4*(t-4)*p)
    (order : p ≤ q*(q+1)/2+1)
    (tr₀ : q*q+q+1 ≤ r₀*q+p)
    (conj₀ : SquareDegree q ∨ (p-q-1)^2 ≤ r₀*(r₀*q+p-(q*q+q+1)))
    (tr₁ : 3*p ≤ r₁*(q+4))
    (conj₁ : SquareDegree (q+4) ∨ p^2 ≤ r₁*(r₁*(q+4)-3*p))
    (tr₂ : 2*p ≤ r₂*(q+2))
    (conj₂ : ¬ SquareDegree (q+2) → r₂%2=0)
    (dimension : 1+r₀+r₁+r₂ ≤ s) : q ≤ 16 := by
  have exterior : ExteriorBound q s := ⟨cap,Nat.le_trans (Nat.le_add_right ..) pairs⟩
  have bound := quotient_degree_le_eighteen q p s r₀ r₁ r₂ even exterior column order tr₀ conj₀ tr₁ conj₁ tr₂ conj₂ dimension
  by_cases eq : q=18
  · subst q
    exfalso
    have hiS : s ≤ 117 := cap
    have c := column 117 hiS
    have loP : 86 ≤ p := by omega
    have c₀ := conj₀.resolve_left (not_square_between 18 (by decide) (by decide))
    have c₁ := conj₁.resolve_left (not_square_between 22 (by decide) (by decide))
    exact degree_eighteen_excluded p s r₀ r₁ r₂ hiS ⟨loP,order⟩ pairs column c₀ c₁ tr₂ dimension
  · omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.quotient_degree_le_eighteen

#print axioms Erdos552.QuotientSpectrum.quotient_degree_le_sixteen
