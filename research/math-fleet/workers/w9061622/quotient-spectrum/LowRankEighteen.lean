module

public import Init

@[expose] public section

namespace Erdos552.QuotientSpectrum

/-- Each core vertex removes one distinct unordered pair of exterior
vertices from the count of pairs with a possible exterior common neighbor. -/
abbrev ExteriorPairBound (q p s : Nat) : Prop :=
  (2*(q+1)*(s-2*q-2)-s)^2 + 32*p*s ≤ s^2*(4*s-3)

private theorem exterior_at_86 : ∀ s : Fin 118, ExteriorPairBound 18 86 s.val → s.val ≤ 64 := by decide
private theorem exterior_at_92 : ∀ s : Fin 118, ExteriorPairBound 18 92 s.val → s.val ≤ 63 := by decide

private theorem lowerPairs (a b s : Nat) (h : a ≤ b) (eq : ExteriorPairBound 18 b s) :
    ExteriorPairBound 18 a s :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right s (Nat.mul_le_mul_left 32 h)) _) eq

private theorem constant_low : ∀ i : Fin 81,
    let p := 92+i.val
    25*(25*18 + p - 343) < (p-19)^2 := by decide

/-- Joint row-space dimension and the strengthened exterior two-walk count
exclude q = 18. The hypotheses are integer consequences of the graph. -/
theorem degree_eighteen_excluded (p s r₀ r₁ r₂ : Nat)
    (cap : s ≤ 117) (components : 86 ≤ p ∧ p ≤ 172)
    (ext : ExteriorPairBound 18 p s)
    (column : ∀ t, s ≤ t → t*343 ≤ 4*(t-4)*p)
    (constant : (p-19)^2 ≤ r₀*(r₀*18+p-343))
    (alternating : p^2 ≤ r₁*(r₁*22-3*p))
    (zero : 2*p ≤ r₂*20) (dimension : 1+r₀+r₁+r₂ ≤ s) : False := by
  let s' : Fin 118 := ⟨s,by omega⟩
  have cap64 : s ≤ 64 := exterior_at_86 s' (lowerPairs 86 p s components.1 ext)
  have col := column 64 cap64
  have hp : 92 ≤ p := by omega
  have cap63 : s ≤ 63 := exterior_at_92 s' (lowerPairs 92 p s hp ext)
  have constRank : 26 ≤ r₀ := by
    by_cases hr : 26 ≤ r₀
    · exact hr
    · have h₀ : r₀ ≤ 25 := by omega
      have prod := Nat.mul_le_mul h₀
        (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right 18 h₀) p) 343)
      let t : Fin 81 := ⟨p-92,by omega⟩
      have contra := constant_low t
      dsimp only at contra
      have id : 92+t.val = p := by change 92+(p-92)=p; omega
      rw [id] at contra
      exact False.elim (Nat.not_le_of_gt contra (Nat.le_trans constant prod))
  have altRank : 27 ≤ r₁ := by
    by_cases hr : 27 ≤ r₁
    · exact hr
    · have h₁ : r₁ ≤ 26 := by omega
      have right : r₁*22-3*p ≤ 296 := by omega
      have prod := Nat.mul_le_mul h₁ right
      have le : 92^2 ≤ p^2 := Nat.pow_le_pow_left hp 2
      omega
  have restRank : 10 ≤ r₂ := by omega
  omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.degree_eighteen_excluded
