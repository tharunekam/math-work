module

public import QuotientDegreeBound
public import ExteriorTraceTransfer

public section

namespace Erdos552.QuotientSpectrum

open ExteriorSpectrum

/-- Clearing the column Cauchy bound at s also gives its relaxed version at every larger t. -/
private theorem relax_column (q p s : Nat) (s4 : 4 ≤ s) (positive : H q < 4*p)
    (columns : 16*p ≤ Lambda q p*s) : ∀ t, s ≤ t → t*H q ≤ 4*(t-4)*p := by
  intro t st
  have relaxed := Nat.le_trans columns (Nat.mul_le_mul_left (Lambda q p) st)
  have recover : Lambda q p + H q = 4*p := Nat.sub_add_cancel (Nat.le_of_lt positive)
  have id : Lambda q p*t + H q*t = (4*p)*t := by rw [← Nat.add_mul, recover]
  have id' : 4*(t-4)*p+16*p = (4*p)*t := by
    calc 4*(t-4)*p+16*p = (4*p)*((t-4)+4) := by grind only
      _ = _ := by rw [Nat.sub_add_cancel (show 4 ≤ t by omega)]
  rw [Nat.mul_comm t (H q)]
  omega

/-- The missing ordered pairs and exterior wedge count give the strengthened
exterior inequality even when the signed lower estimate of the degree sum is negative. -/
private theorem pair_count_bound (q p s m : Nat) (one : 1 ≤ s)
    (available : 8*p ≤ s*(s-1)) (min : (q+1)*(s-2*q-2) ≤ m)
    (wedges : m*(m-s) ≤ s*(s*(s-1)-8*p)) : ExteriorPairBound q p s := by
  let A := (q+1)*(s-2*q-2)
  let P := (p:Int)
  let S := (s:Int)
  let M := (m:Int)
  let L := (A:Int)
  have ML : L ≤ M := Int.ofNat_le.mpr min
  have s0 : 0 ≤ S := by omega
  have m0 : 0 ≤ M := by omega
  have h3 : 3 ≤ 4*s := by omega
  have av := Int.ofNat_le.mpr available
  simp only [Int.natCast_mul, Int.ofNat_sub one] at av
  change 8*P ≤ S*(S-1) at av
  have pos := Int.mul_nonneg s0 (Int.sub_nonneg_of_le av)
  have energy : M*M ≤ M*S + S*(S*(S-1)-8*P) := by
    by_cases large : s ≤ m
    · have w := Int.ofNat_le.mpr wedges
      simp only [Int.natCast_mul,Int.ofNat_sub large,Int.ofNat_sub available,Int.ofNat_sub one] at w
      change M*(M-S) ≤ S*(S*(S-1)-8*P) at w
      have id : M*(M-S) = M*M-M*S := by grind only
      omega
    · have left := Int.mul_le_mul_of_nonneg_left (show M ≤ S by omega) m0
      omega
  have ds : (2*M-S)^2+32*P*S ≤ S^2*(4*S-3) := by
    have id : S^2*(4*S-3)-((2*M-S)^2+32*P*S) = 4*(M*S+S*(S*(S-1)-8*P)-M*M) := by grind only
    omega
  have factor : 2*(q+1)*(s-2*q-2) = 2*A := by dsimp [A]; grind only
  unfold ExteriorPairBound
  rw [factor]
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.ofNat_sub h3]
  by_cases h : s ≤ 2*A
  · rw [Int.ofNat_sub h, Int.natCast_mul]
    change (2*L-S)^2+32*P*S ≤ S^2*(4*S-3)
    have low : S ≤ 2*L := by omega
    have nz := Int.mul_nonneg (show 0 ≤ M-L by omega) (show 0 ≤ M+L-S by omega)
    have id : (2*M-S)^2-(2*L-S)^2 = 4*((M-L)*(M+L-S)) := by grind only
    omega
  · rw [Nat.sub_eq_zero_of_le (show 2*A ≤ s by omega)]
    change 0+32*P*S ≤ S^2*(4*S-3)
    have s2 := Int.mul_nonneg s0 s0
    have id : S^2*(4*S-3)-32*P*S = 4*(S*(S*(S-1)-8*P))+S*S := by grind only
    omega

private theorem small_nonsquares : ¬ SquareDegree 14 ∧ ¬ SquareDegree 18 ∧ ¬ SquareDegree 20 := by
  have bound (n : Nat) (lo : 10 ≤ n) (hi : n ≤ 24) (h16 : n ≠ 16) : ¬ SquareDegree n := by
    rintro ⟨a,h⟩
    by_cases low : a ≤ 3
    · have sq := Nat.mul_le_mul low low
      omega
    · by_cases high : 5 ≤ a
      · have sq := Nat.mul_le_mul high high
        omega
      · have eq : a=4 := by omega
        subst a; omega
  exact ⟨bound 14 (by decide) (by decide) (by decide),bound 18 (by decide) (by decide) (by decide),
    bound 20 (by decide) (by decide) (by decide)⟩

/-- The exterior transfer energy together with all three quotient-space rank
constraints bounds every even quotient degree by twelve. All variables are
nonnegative integer counts. No graph spectral assertion is assumed implicitly. -/
theorem quotient_degree_le_twelve (q p s m a b c : Nat) (even : q%2=0)
    (size : 2*q+2 ≤ s ∧ s ≤ 6*q+9) (order : p ≤ q*(q+1)/2+1)
    (columns : 16*p ≤ Lambda q p*s) (positive : H q < 4*p)
    (diag : (q+1)*Lambda q p ≤ 8*p)
    (tr₀ : H q ≤ a*q+p) (conj₀ : SquareDegree q ∨ (p-q-1)^2 ≤ a*(a*q+p-H q))
    (tr₁ : 3*p ≤ b*(q+4)) (conj₁ : SquareDegree (q+4) ∨ p^2 ≤ b*(b*(q+4)-3*p))
    (tr₂ : 2*p ≤ c*(q+2)) (conj₂ : ¬ SquareDegree (q+2) → c%2=0)
    (dimension : 1+a+b+c ≤ s) (available : 8*p ≤ s*(s-1))
    (extMin : (q+1)*(s-2*q-2) ≤ m)
    (energy : (q*a+(q+4)*b+(q+2)*c+(q+1)^2)*Lambda q p+4*p*s
      ≤ m*Lambda q p+((H q+4*p)*Lambda q p+16*p*(q+1)))
    (wedges : m*(m-s) ≤ s*(s*(s-1)-8*p)) : q ≤ 12 := by
  by_cases small : q ≤ 12
  · exact small
  · exfalso
    have hsize := size.1
    have cap := quotient_degree_le_sixteen q p s a b c even size.2
      (pair_count_bound q p s m (by omega) available extMin wedges)
      (relax_column q p s (by omega) positive columns) order tr₀ conj₀ tr₁ conj₁ tr₂ conj₂ dimension
    have cases : q=14 ∨ q=16 := by omega
    apply exclude_fourteen_sixteen q p s m a b c cases columns positive diag size
    · refine ⟨tr₀, ?_⟩
      rcases cases with rfl | rfl
      · exact Or.inr (conj₀.resolve_left small_nonsquares.1)
      · exact Or.inl rfl
    · refine ⟨tr₁, ?_⟩
      rcases cases with rfl | rfl
      · exact conj₁.resolve_left small_nonsquares.2.1
      · exact conj₁.resolve_left small_nonsquares.2.2
    · refine ⟨tr₂, ?_⟩
      rcases cases with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (conj₂ small_nonsquares.2.1)
    · exact extMin
    · exact energy
    · exact wedges

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.quotient_degree_le_twelve
