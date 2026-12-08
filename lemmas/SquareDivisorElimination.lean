import lemmas.SquareDenominatorBound

namespace SquareAdditiveSearch

/-- Both orders of the factor carrying the full block are allowed. -/
def FactorOrientation (K m d e : Nat) : Prop :=
  K*d = m+e ∨ e = m+K*d

private theorem gapParameters {K L r s m : Nat} (hK : 0 < K) (hL : 0 < L)
    (prod : r*s=K*L) (sep : s=m+r) (div : K∣r ∨ K∣s) :
    ∃ d e : Nat, 0<d ∧ 0<e ∧ e*d=L ∧ FactorOrientation K m d e := by
  rcases div with ⟨d,hr⟩ | ⟨d,hs⟩
  · have eq : K*(s*d)=K*L := by
      calc
        K*(s*d) = (K*d)*s := by ac_rfl
        _ = r*s := by rw [← hr]
        _ = K*L := prod
    have ed := Nat.eq_of_mul_eq_mul_left hK eq
    have dp : 0<d := Nat.pos_of_mul_pos_left (ed.symm ▸ hL)
    have sp : 0<s := Nat.pos_of_mul_pos_right (ed.symm ▸ hL)
    exact ⟨d,s,dp,sp,ed,Or.inr (by simpa [hr] using sep)⟩
  · have eq : K*(r*d)=K*L := by
      calc
        K*(r*d) = r*(K*d) := by ac_rfl
        _ = r*s := by rw [← hs]
        _ = K*L := prod
    have ed := Nat.eq_of_mul_eq_mul_left hK eq
    have dp : 0<d := Nat.pos_of_mul_pos_left (ed.symm ▸ hL)
    have rp : 0<r := Nat.pos_of_mul_pos_right (ed.symm ▸ hL)
    exact ⟨d,r,dp,rp,ed,Or.inl (hs.symm.trans sep)⟩

/-- Eliminate the common root with both possible signs. The first branch
    has a nonzero signed denominator. The second has a positive sum because
    both d's are positive in the application. -/
theorem eliminate_orientations {K m d₁ e₁ d₂ e₂ : Nat}
    (a : FactorOrientation K m d₁ e₁) (b : FactorOrientation K m d₂ e₂)
    (different : e₁*d₁ ≠ e₂*d₂) :
    (d₁ ≠ d₂ ∧ K*d₁+e₂=K*d₂+e₁) ∨ K*(d₁+d₂)=e₁+e₂ := by
  have same (eq : K*d₁+e₂=K*d₂+e₁) : d₁ ≠ d₂ := by
    intro dd
    subst d₂
    have ee : e₁=e₂ := by omega
    exact different (by rw [ee])
  rcases a with a | a <;> rcases b with b | b
  · exact Or.inl ⟨same (by omega),by omega⟩
  · exact Or.inr (by rw [Nat.mul_add]; omega)
  · exact Or.inr (by rw [Nat.mul_add]; omega)
  · exact Or.inl ⟨same (by omega),by omega⟩

/-- Exact divisor equations for every odd prime-power part of a common
    denominator q = p^k*h of rational square roots at three fixed columns.
    The positive pairs e_i*d_i factor the fixed numbers gap_i*h². Each
    allowable p^(2k) is determined by one of the two displayed equations. -/
theorem denominator_divisor_equations {p k h D E u v w : Nat}
    (prime : 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p)
    (odd : p%2=1) (unit : p.Coprime u) (hh : 0<h) (hD : 0<D) (de : D<E)
    (first : v^2=u^2+D*(p^k*h)^2) (second : w^2=u^2+E*(p^k*h)^2) :
    ∃ d₁ e₁ d₂ e₂ : Nat, 0<d₁ ∧ 0<e₁ ∧ 0<d₂ ∧ 0<e₂ ∧
      e₁*d₁=D*h^2 ∧ e₂*d₂=E*h^2 ∧
      ((d₁≠d₂ ∧ p^(2*k)*d₁+e₂=p^(2*k)*d₂+e₁) ∨
        p^(2*k)*(d₁+d₂)=e₁+e₂) := by
  have hp := Nat.lt_trans Nat.zero_lt_one prime.1
  have hE : 0<E := by omega
  obtain ⟨uv,fv⟩ := clearedGapFactors hp hh hD first
  obtain ⟨uw,fw⟩ := clearedGapFactors hp hh hE second
  have divv := primePowerSigned (k:=k) prime odd unit (Nat.le_of_lt uv)
    (show p^(2*k)∣(v-u)*(v+u) from ⟨_,fv⟩)
  have divw := primePowerSigned (k:=k) prime odd unit (Nat.le_of_lt uw)
    (show p^(2*k)∣(w-u)*(w+u) from ⟨_,fw⟩)
  obtain ⟨d₁,e₁,p₁,r₁,eq₁,o₁⟩ := gapParameters (Nat.pow_pos hp)
    (Nat.mul_pos hD (Nat.pow_pos hh)) fv (show v+u=(u+u)+(v-u) by omega) divv
  obtain ⟨d₂,e₂,p₂,r₂,eq₂,o₂⟩ := gapParameters (Nat.pow_pos hp)
    (Nat.mul_pos hE (Nat.pow_pos hh)) fw (show w+u=(u+u)+(w-u) by omega) divw
  have diff : e₁*d₁ ≠ e₂*d₂ := by
    rw [eq₁,eq₂]
    exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right de (Nat.pow_pos hh))
  exact ⟨d₁,e₁,d₂,e₂,p₁,r₁,p₂,r₂,eq₁,eq₂,eliminate_orientations o₁ o₂ diff⟩

end SquareAdditiveSearch

#print axioms SquareAdditiveSearch.denominator_divisor_equations
