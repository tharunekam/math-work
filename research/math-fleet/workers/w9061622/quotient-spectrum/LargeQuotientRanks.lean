module

public import LargeQuotientExterior

public section

namespace Erdos552.QuotientSpectrum

/-- Monotonicity of the residual Cauchy product once its residual energy is nonnegative. -/
private theorem enlarge (r R q x : Int) (h : r ≤ R) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (energy : 0 ≤ r*q+x) : r*(r*q+x) ≤ R*(R*q+x) := by
  have pos := Int.mul_nonneg hR hq
  have prod := Int.mul_nonneg (show 0 ≤ R-r by omega) (show 0 ≤ R*q+(r*q+x) by omega)
  have id : R*(R*q+x)-r*(r*q+x) = (R-r)*(R*q+(r*q+x)) := by grind only
  omega

/-- An integral, denominator-cleared interpolation of the constant-space
Cauchy obstruction between the column-sum lower bound and the actual p. -/
private theorem constant_obstruction (k p r : Int) (hk : 36 ≤ k)
    (rank : r ≤ 5*k-1) (dimension : 5*k*((2*k)^2+2*k+1) ≤ (20*k-16)*p)
    (trace : 0 ≤ r*(2*k)+p-((2*k)^2+2*k+1))
    (cauchy : (p-2*k-1)^2 ≤ r*(r*(2*k)+p-((2*k)^2+2*k+1)))
    (positive : 0 < 5*(2*k)^5-380*(2*k)^4+1609*(2*k)^3-2412*(2*k)^2+1057*(2*k)+544) : False := by
  let q := 2*k
  let H := q^2+q+1
  let T := 5*k
  let R := T-1
  let a := 4*T-16
  let b := T*H
  have col : 0 ≤ a*p-b := by
    change 0 ≤ (4*(5*k)-16)*p-5*k*((2*k)^2+2*k+1)
    have same : 4*(5*k)-16 = 20*k-16 := by omega
    rw [same]; omega
  have widened := enlarge r R q (p-H) rank (by dsimp [R,T]; omega) (by dsimp [q]; omega)
    (show 0 ≤ r*q+(p-H) by change 0 ≤ r*(2*k)+(p-((2*k)^2+2*k+1)); omega)
  have small : (p-q-1)^2 ≤ R*(R*q+p-H) := by
    have eqr : r*(r*q+(p-H)) = r*(r*q+p-H) := by grind only
    have eqR : R*(R*q+(p-H)) = R*(R*q+p-H) := by grind only
    change (p-q-1)^2 ≤ r*(r*q+p-H) at cauchy
    omega
  let u := k-36
  have hU : 0 ≤ u := by omega
  have u2 := Int.mul_nonneg hU hU
  have u3 := Int.mul_nonneg u2 hU
  have grad : 0 ≤ 2*b-a*(2*q+2+R) := by
    have id : 2*b-a*(2*q+2+R) = 40*(u*u*u)+4160*(u*u)+144134*u+1663720 := by
      dsimp [a,b,H,T,R,q,u]; grind only
    omega
  have extra := Int.mul_nonneg col (show 0 ≤ a*p+b-a*(2*q+2+R) by omega)
  let F := (p-q-1)^2-R*(R*q+p-H)
  let base := (b-a*(q+1))^2-R*(a*a*(R*q-H)+a*b)
  have expanding : a*a*F = base + (a*p-b)*(a*p+b-a*(2*q+2+R)) := by
    dsimp [F,base]; grind only
  have factor : 4*base = 5*q*(5*q^5-380*q^4+1609*q^3-2412*q^2+1057*q+544) := by
    dsimp [base,a,b,H,T,R,q]; grind only
  have basepos := Int.mul_pos (a:=5*q) (b:=5*q^5-380*q^4+1609*q^3-2412*q^2+1057*q+544)
    (by dsimp [q]; omega) positive
  have apos : 0 ≤ a := by dsimp [a,T]; omega
  have negative := Int.mul_nonneg (Int.mul_nonneg apos apos) (show 0 ≤ -F by dsimp [F]; omega)
  have opposite : (a*a)*(-F) = -(a*a*F) := by grind only
  omega

/-- The corresponding obstruction on the alternating space uses just the
weaker principal-space consequence q²+q+1 ≤ 4p. -/
private theorem alternating_obstruction (k p r : Int) (hk : 0 < k) (pnonneg : 0 ≤ p)
    (rank : r ≤ 5*k) (dimension : (2*k)^2+2*k+1 ≤ 4*p)
    (trace : 0 ≤ r*(2*k+4)-3*p) (cauchy : p^2 ≤ r*(r*(2*k+4)-3*p))
    (positive : 0 < (2*k)^4-68*(2*k)^3-367*(2*k)^2+32*(2*k)+1) : False := by
  let q := 2*k
  let T := 5*k
  let H := q^2+q+1
  have widened := enlarge r T (q+4) (-(3*p)) rank (by dsimp [T]; omega) (by dsimp [q]; omega)
    (show 0 ≤ r*(q+4)+ -(3*p) by change 0 ≤ r*(2*k+4)+ -(3*p); omega)
  have small : p^2+3*T*p-T*T*(q+4) ≤ 0 := by
    have er : r*(r*(q+4)+ -(3*p)) = r*(r*(q+4)-3*p) := by grind only
    have eT : T*(T*(q+4)+ -(3*p)) = T*T*(q+4)-3*T*p := by grind only
    change p^2 ≤ r*(r*(q+4)-3*p) at cauchy
    omega
  have sq := Int.mul_nonneg (show 0 ≤ q by dsimp [q]; omega) (show 0 ≤ q by dsimp [q]; omega)
  have hH : 0 ≤ H := by
    have id : q^2=q*q := by grind only
    dsimp [H]; omega
  have product := Int.mul_nonneg (show 0 ≤ 4*p-H by exact Int.sub_nonneg_of_le dimension)
    (show 0 ≤ 4*p+H+12*T by dsimp [T]; omega)
  have base : H^2+12*T*H-16*(T*T*(q+4)) = q^4-68*q^3-367*q^2+32*q+1 := by
    dsimp [H,T,q]; grind only
  change 0 < q^4-68*q^3-367*q^2+32*q+1 at positive
  have transfer : 16*(p^2+3*T*p-T*T*(q+4)) = H^2+12*T*H-16*(T*T*(q+4)) + (4*p-H)*(4*p+H+12*T) := by
    grind only
  omega

/-- Conjugacy permits an exception to a residual Cauchy bound only at a square. -/
abbrev SquareDegree (q : Nat) : Prop := ∃ a : Nat, q = a*a

private theorem next_four (q : Nat) (hq : 72 ≤ q) (square : SquareDegree q) :
    74 ≤ q ∧ ¬ SquareDegree (q+4) := by
  obtain ⟨a,ha⟩ := square
  have low : 9 ≤ a := by
    by_cases h : a ≤ 8
    · have sq := Nat.mul_le_mul h h
      omega
    · omega
  have aa := Nat.mul_le_mul low low
  refine ⟨by omega, ?_⟩
  rintro ⟨b,hb⟩
  by_cases le : b ≤ a
  · have small := Nat.mul_le_mul le le
    omega
  · have reach : a+1 ≤ b := by omega
    have gap := Nat.mul_le_mul reach reach
    have first : (a+1)*(a+1) = a*a+2*a+1 := by grind only
    omega

/-- No even quotient of degree at least 72 satisfies the exterior size,
column sum, constant- and alternating-space rank constraints. The two
Cauchy inequalities are needed only outside their respective square cases. -/
theorem large_rank_exclusion (q p s r₀ r₁ : Nat) (hq : 72 ≤ q) (even : q%2=0)
    (sup : s ≤ 6*q+9) (ext : (2*(q+1)*(s-2*q-2)-s)^2 ≤ s^2*(4*s-3))
    (column : ∀ t, s ≤ t → t*(q*q+q+1) ≤ 4*(t-4)*p)
    (trace₀ : q*q+q+1 ≤ r₀*q+p)
    (conj₀ : SquareDegree q ∨ (p-q-1)^2 ≤ r₀*(r₀*q+p-(q*q+q+1)))
    (trace₁ : 3*p ≤ r₁*(q+4))
    (conj₁ : SquareDegree (q+4) ∨ p^2 ≤ r₁*(r₁*(q+4)-3*p))
    (joint : 1+r₀+r₁ ≤ s) : False := by
  let k := q/2
  let T := 5*k
  have qk : q=2*k := by omega
  have cap : s ≤ T := large_exterior_bound q s hq even sup ext
  have col := column T cap
  have weak : q*q+q+1 ≤ 4*p := by
    apply Nat.le_of_mul_le_mul_left (c:=T) _ (by dsimp [T,k]; omega)
    calc T*(q*q+q+1) ≤ 4*(T-4)*p := col
      _ ≤ (4*T)*p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 4 (Nat.sub_le ..))
      _ = T*(4*p) := by grind only
  have prod := Nat.mul_le_mul_right q (show 4 ≤ q by omega)
  have bigP : q+1 ≤ p := by omega
  let K := (k:Int)
  let Q := (q:Int)
  let P := (p:Int)
  have qK : Q=2*K := by omega
  have k36 : 36 ≤ K := by omega
  have pp : Q^2 = Q*Q := by grind only
  rcases conj₀ with sq | cauchy
  · obtain ⟨q74,no⟩ := next_four q hq sq
    rcases conj₁ with bad | cay
    · exact no bad
    · have dim := Int.ofNat_le.mpr weak
      have tr := Int.ofNat_le.mpr trace₁
      have cc := Int.ofNat_le.mpr cay
      have ps := Int.ofNat_lt.mpr (rank_quartic_cutoff q74)
      simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add, Int.ofNat_sub trace₁] at dim tr cc ps
      apply alternating_obstruction K P (r₁:Int) (by omega) (by omega) (by omega)
      · rw [← qK, pp]
        exact dim
      · rw [← qK]; exact Int.sub_nonneg_of_le tr
      · rw [← qK]; exact cc
      · rw [← qK]; change 68*Q^3+367*Q^2 < Q^4+32*Q+1 at ps; omega
  · have t4 : 4 ≤ T := by dsimp [T,k]; omega
    have tr := Int.ofNat_le.mpr trace₀
    have cc := Int.ofNat_le.mpr cauchy
    have dim := Int.ofNat_le.mpr col
    have ps := Int.ofNat_lt.mpr (quintic_cutoff hq)
    have pq : q ≤ p := by omega
    have pq1 : 1 ≤ p-q := by omega
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.ofNat_sub pq1,
      Int.ofNat_sub pq, Int.ofNat_sub trace₀, Int.ofNat_sub t4] at tr cc dim ps
    apply constant_obstruction K P (r₀:Int) k36 (by omega)
    · rw [← qK,pp]
      change 5*K*(Q*Q+Q+1) ≤ 4*(5*K-4)*P at dim
      have eq : 4*(5*K-4) = 20*K-16 := by omega
      rwa [eq] at dim
    · rw [← qK,pp]; exact Int.sub_nonneg_of_le tr
    · rw [← qK,pp]; exact cc
    · rw [← qK]; change 380*Q^4+2412*Q^2 < 5*Q^5+1609*Q^3+1057*Q+544 at ps; omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.large_rank_exclusion
