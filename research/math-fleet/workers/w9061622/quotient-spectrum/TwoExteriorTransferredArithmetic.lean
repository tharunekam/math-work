module

public import Init

@[expose] public section

namespace Erdos552.QuotientSpectrum

/-- The degree-five obstruction is positive throughout the range q ≥ 72.
The coefficients of its translate to t = q−72 are all positive. -/
theorem quintic_cutoff {q : Nat} (hq : 72 ≤ q) :
    380*q^4 + 2412*q^2 < 5*q^5 + 1609*q^3 + 1057*q + 544 := by
  let t := q - 72
  have shift : q = t + 72 := by omega
  have id : 5*q^5 + 1609*q^3 + 1057*q + 544 = 380*q^4 + 2412*q^2 +
      (5*t^5 + 1420*t^4 + 151369*t^3 + 7188012*t^2 + 129186337*t + 50651752) := by
    rw [shift]
    grind only
  omega

/-- Threshold for the fourth-degree rank inequality. -/
theorem rank_quartic_cutoff {q : Nat} (hq : 74 ≤ q) :
    68*q^3 + 367*q^2 < q^4 + 32*q + 1 := by
  let t := q - 74
  have shift : q = t + 74 := by omega
  have id : q^4 + 32*q + 1 = 68*q^3 + 367*q^2 +
      (t^4 + 228*t^3 + 17393*t^2 + 449508*t + 424021) := by
    rw [shift]
    grind only
  omega

/-- Threshold for the exterior-neighborhood fourth-degree inequality. -/
theorem exterior_quartic_cutoff {q : Nat} (hq : 72 ≤ q) :
    139*q^3 + 100*q^2 < 2*q^4 + 12*q + 16 := by
  let t := q - 72
  have shift : q = t + 72 := by omega
  have id : 2*q^4 + 12*q + 16 = 139*q^3 + 100*q^2 +
      (2*t^4 + 437*t^3 + 32084*t^2 + 809868*t + 1348720) := by
    rw [shift]
    grind only
  omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.quintic_cutoff
#print axioms Erdos552.QuotientSpectrum.rank_quartic_cutoff
#print axioms Erdos552.QuotientSpectrum.exterior_quartic_cutoff

namespace Erdos552.QuotientSpectrum

/-- Starting at z=5k+1, the squared exterior obstruction is positive all
the way to 12k+9. Here q=2k and the exterior size is z+t. -/
private theorem exterior_interval (k t : Int) (hk : 36 ≤ k) (ht : 0 ≤ t)
    (top : t ≤ 7*k+8)
    (threshold : 0 < 2*(2*k)^4-139*(2*k)^3-100*(2*k)^2+12*(2*k)+16) :
    let s := 5*k+1+t
    s^2*(4*s-3) < ((4*k+1)*s-4*(2*k+1)^2)^2 := by
  dsimp only
  let z := 5*k + 1
  let b := k-36
  have hb : 0 ≤ b := by omega
  have bb := Int.mul_nonneg hb hb
  have bbb := Int.mul_nonneg bb hb
  have lin : 0 ≤ 32*k^3-348*k^2-128*k-12 := by
    have eq : 32*k^3-348*k^2-128*k-12 = 32*(b*b*b)+3108*(b*b)+99232*b+1037364 := by
      dsimp [b]; grind only
    omega
  have quad : 0 ≤ 16*k^2-52*k-8-4*t := by
    have eq : 16*k^2-52*k-8-4*(7*k+8) = 16*(b*b)+1072*b+17816 := by
      dsimp [b]; grind only
    omega
  have l := Int.mul_nonneg ht lin
  have u := Int.mul_nonneg (Int.mul_nonneg ht ht) quad
  have base : 2*(((4*k+1)*z-4*(2*k+1)^2)^2-z^2*(4*z-3)) =
      2*(2*k)^4-139*(2*k)^3-100*(2*k)^2+12*(2*k)+16 := by dsimp [z]; grind only
  have delta : ((4*k+1)*(z+t)-4*(2*k+1)^2)^2-(z+t)^2*(4*(z+t)-3) =
      (((4*k+1)*z-4*(2*k+1)^2)^2-z^2*(4*z-3)) +
      t*(32*k^3-348*k^2-128*k-12) + (t*t)*(16*k^2-52*k-8-4*t) := by
    dsimp [z]; grind only
  change (z+t)^2*(4*(z+t)-3) < ((4*k+1)*(z+t)-4*(2*k+1)^2)^2
  omega

/-- The exterior matching and C4-free inequalities give a linear exterior
bound in every even quotient degree at least 72. -/
theorem large_exterior_bound (q s : Nat) (hq : 72 ≤ q) (even : q%2=0)
    (upper : s ≤ 6*q+9)
    (exterior : (2*(q+1)*(s-2*q-2)-s)^2 ≤ s^2*(4*s-3)) : s ≤ 5*(q/2) := by
  let k := q/2
  have eq : q = 2*k := by omega
  by_cases done : s ≤ 5*k
  · exact done
  · have su : 2*q ≤ s := by omega
    have suu : 2 ≤ s-2*q := by omega
    have h5 : 5 ≤ s-2*q-2 := by omega
    have mult := Nat.mul_le_mul_left (2*(q+1)) h5
    have enough : s ≤ 2*(q+1)*(s-2*q-2) := by omega
    have ss : 3 ≤ 4*s := by omega
    have raw := Int.ofNat_le.mpr exterior
    simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add, Int.ofNat_sub enough,
      Int.ofNat_sub suu, Int.ofNat_sub su, Int.ofNat_sub ss] at raw
    let K := (k : Int)
    let S := (s : Int)
    have qK : (q : Int) = 2*K := by omega
    have hK : 36 ≤ K := by omega
    have step := Int.ofNat_lt.mpr (exterior_quartic_cutoff hq)
    simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add] at step
    have pos : 0 < 2*(2*K)^4-139*(2*K)^3-100*(2*K)^2+12*(2*K)+16 := by rw [← qK]; omega
    let t := S-(5*K+1)
    have ext := exterior_interval K t hK (by omega) (by omega) pos
    have yz : 5*K+1+t = S := by omega
    dsimp only at ext
    rw [yz] at ext
    have id : 2*((q:Int)+1)*(S-2*(q:Int)-2)-S = (4*K+1)*S-4*(2*K+1)^2 := by rw [qK]; grind only
    change (2*((q:Int)+1)*(S-2*(q:Int)-2)-S)^2 ≤ S^2*(4*S-3) at raw
    rw [id] at raw
    omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.large_exterior_bound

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

namespace Erdos552.QuotientSpectrum

private structure Bounds where
  exterior : Nat
  minComp : Nat
  constantRank : Nat
  alternatingRank : Nat
  zeroRank : Nat

private def bounds : Nat → Bounds
  | 20 => ⟨73,112,30,31,12⟩
  | 22 => ⟨76,134,34,36,12⟩
  | 24 => ⟨80,159,39,40,13⟩
  | 26 => ⟨83,185,43,45,14⟩
  | 28 => ⟨87,214,48,50,15⟩
  | 30 => ⟨91,244,52,54,16⟩
  | 32 => ⟨95,276,57,23,17⟩
  | 34 => ⟨99,311,63,65,18⟩
  | 36 => ⟨103,347,19,70,19⟩
  | 38 => ⟨108,386,73,75,20⟩
  | 40 => ⟨112,426,78,81,21⟩
  | 42 => ⟨116,468,84,86,22⟩
  | 44 => ⟨120,513,90,92,23⟩
  | 46 => ⟨124,559,95,98,24⟩
  | 48 => ⟨129,608,101,104,25⟩
  | 50 => ⟨133,658,107,110,26⟩
  | 52 => ⟨137,710,113,116,27⟩
  | 54 => ⟨141,765,120,123,28⟩
  | 56 => ⟨146,821,126,129,29⟩
  | 58 => ⟨150,880,132,136,30⟩
  | 60 => ⟨154,940,139,45,31⟩
  | 62 => ⟨159,1002,145,149,32⟩
  | 64 => ⟨163,1067,33,156,33⟩
  | 66 => ⟨167,1133,159,162,34⟩
  | 68 => ⟨171,1202,166,169,35⟩
  | 70 => ⟨176,1272,173,176,36⟩
  | _ => ⟨0,0,0,0,0⟩

/-- The two rational trace tests use the nonsquare bound when the indicated
even integer is not one of the even squares in the audited range. -/
abbrev ConstantRankBound (q p r : Nat) : Prop :=
  q*q+q+1 ≤ r*q+p ∧
  (q = 36 ∨ q = 64 ∨ (p-q-1)^2 ≤ r*(r*q+p-(q*q+q+1)))

abbrev AlternatingRankBound (q p r : Nat) : Prop :=
  3*p ≤ r*(q+4) ∧
  (q+4 = 36 ∨ q+4 = 64 ∨ p^2 ≤ r*(r*(q+4)-3*p))

abbrev ExteriorBound (q s : Nat) : Prop :=
  s ≤ 6*q+9 ∧ (2*(q+1)*(s-2*q-2)-s)^2 ≤ s^2*(4*s-3)

private theorem monoConstant (q p a b : Nat) (h : a ≤ b)
    (ha : ConstantRankBound q p a) : ConstantRankBound q p b := by
  have le := Nat.add_le_add_right (Nat.mul_le_mul_right q h) p
  refine ⟨Nat.le_trans ha.1 le,?_⟩
  rcases ha.2 with hq | hq | hs
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Nat.le_trans hs (Nat.mul_le_mul h (Nat.sub_le_sub_right le _) )))

private theorem monoAlternating (q p a b : Nat) (h : a ≤ b)
    (ha : AlternatingRankBound q p a) : AlternatingRankBound q p b := by
  have le := Nat.mul_le_mul_right (q+4) h
  refine ⟨Nat.le_trans ha.1 le,?_⟩
  rcases ha.2 with hq | hq | hs
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Nat.le_trans hs (Nat.mul_le_mul h (Nat.sub_le_sub_right le _))))

private def indexQ (k : Fin 26) : Nat := 20+2*k.val
private def U (q : Nat) := q*(q+1)/2+1

private theorem exterior_table : ∀ (k : Fin 26) (i : Fin 430),
    ExteriorBound (indexQ k) i.val → i.val ≤ (bounds (indexQ k)).exterior := by
  intro k
  have e : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl 
  all_goals
    set_option maxRecDepth 5000 in
    set_option maxHeartbeats 0 in decide

private theorem row_data : ∀ k : Fin 26,
    let q := indexQ k
    let b := bounds q
    (2*q+2 ≤ b.exterior) ∧
    (4*(b.exterior-4)*(b.minComp-1) < b.exterior*(q*q+q+1)) ∧
    (b.exterior < 1+b.constantRank+b.alternatingRank+b.zeroRank) ∧
    (6*q+9 < 430) := by decide

private theorem rank_data : ∀ k : Fin 26,
    let q := indexQ k
    let b := bounds q
    let a := b.constantRank-1
    let P := b.minComp
    q+1≤P ∧
    (if q=36 ∨ q=64 then a*q+U q < q*q+q+1
      else a ≤ 2*(P-q-1) ∧ a*(a*q+P-(q*q+q+1)) < (P-q-1)^2) ∧
    ¬ AlternatingRankBound q P (b.alternatingRank-1) ∧
    (b.zeroRank - (if q=20 then 2 else 1))*(q+2) < 2*P := by decide

private theorem growSquare {q a P p : Nat} (hq : q+1≤P) (h : P≤p)
    (large : a ≤ 2*(P-q-1)) (bad : a*(a*q+P-(q*q+q+1)) < (P-q-1)^2) :
    a*(a*q+p-(q*q+q+1)) < (p-q-1)^2 := by
  let t := p-P
  have eq : p=P+t := by unfold t; omega
  have shift : p-q-1=(P-q-1)+t := by omega
  have coeff := Nat.mul_le_mul_right t large
  have bound : a*q+p-(q*q+q+1) ≤ a*q+P-(q*q+q+1)+t := by omega
  have prod := Nat.mul_le_mul_left a bound
  rw [Nat.mul_add] at prod
  have sq : (p-q-1)^2 = (P-q-1)^2 + 2*(P-q-1)*t + t*t := by rw [shift]; grind only
  omega

private theorem rank_table (k : Fin 26) (p : Nat)
    (lo : (bounds (indexQ k)).minComp ≤ p) (hi : p ≤ U (indexQ k)) :
    let q := indexQ k
    let b := bounds q
    ¬ ConstantRankBound q p (b.constantRank-1) ∧
      ¬ AlternatingRankBound q p (b.alternatingRank-1) ∧
      (b.zeroRank - (if q=20 then 2 else 1))*(q+2) < 2*p := by
  let q := indexQ k
  let b := bounds q
  have facts := rank_data k
  change q+1≤b.minComp ∧
    (if q=36 ∨ q=64 then (b.constantRank-1)*q+U q < q*q+q+1
      else b.constantRank-1 ≤ 2*(b.minComp-q-1) ∧
        (b.constantRank-1)*((b.constantRank-1)*q+b.minComp-(q*q+q+1)) < (b.minComp-q-1)^2) ∧
    ¬ AlternatingRankBound q b.minComp (b.alternatingRank-1) ∧
    (b.zeroRank - (if q=20 then 2 else 1))*(q+2) < 2*b.minComp at facts
  change b.minComp≤p at lo
  change p≤U q at hi
  refine ⟨?_,?_,Nat.lt_of_lt_of_le facts.2.2.2 (Nat.mul_le_mul_left 2 lo)⟩
  · intro h
    change ConstantRankBound q p (b.constantRank-1) at h
    have test := facts.2.1
    by_cases hq : q=36 ∨ q=64
    · rw [if_pos hq] at test
      exact Nat.not_le_of_gt test (Nat.le_trans h.1 (Nat.add_le_add_left hi _))
    · rw [if_neg hq] at test
      rcases h.2 with h | h | h
      · exact hq (Or.inl h)
      · exact hq (Or.inr h)
      · exact Nat.not_le_of_gt (growSquare facts.1 lo test.1 test.2) h
  · intro h
    change AlternatingRankBound q p (b.alternatingRank-1) at h
    apply facts.2.2.1
    have n := Nat.mul_le_mul_left 3 lo
    refine ⟨Nat.le_trans n h.1,?_⟩
    rcases h.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Nat.le_trans (Nat.pow_le_pow_left lo 2)
        (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left n _)))))

/-- Every rank tuple in the relevant even degrees 20 through 70 contradicts
the dimension available outside the leave squares. The column-sum inequality
is written after clearing its positive denominator. -/
theorem finite_rank_exclusion (q p s r₀ r₁ r₂ : Nat)
    (lo : 20 ≤ q) (hi : q ≤ 70) (even : q%2=0)
    (size : ExteriorBound q s)
    (column : ∀ t, s ≤ t → t*(q*q+q+1) ≤ 4*(t-4)*p)
    (componentUpper : p ≤ q*(q+1)/2+1)
    (constant : ConstantRankBound q p r₀)
    (alternating : AlternatingRankBound q p r₁)
    (zero : 2*p ≤ r₂*(q+2))
    (parity : q=20 → r₂%2=0)
    (dimension : 1+r₀+r₁+r₂ ≤ s) : False := by
  let k : Fin 26 := ⟨(q-20)/2,by omega⟩
  have kq : indexQ k=q := by change 20+2*((q-20)/2)=q; omega
  have facts := row_data k
  dsimp only at facts
  rw [kq] at facts
  let b := bounds q
  have small : s<430 := Nat.lt_of_le_of_lt size.1 facts.2.2.2
  have bound := exterior_table k ⟨s,small⟩
  rw [kq] at bound
  have cap : s≤b.exterior := bound size
  have lower : b.minComp≤p := by
    by_cases h : b.minComp≤p
    · exact h
    · have hle : p≤b.minComp-1 := by omega
      have bad := Nat.le_trans (column b.exterior cap) (Nat.mul_le_mul_left _ hle)
      exact False.elim (Nat.not_le_of_gt facts.2.1 bad)
  have upper : p≤U q := componentUpper
  have results := rank_table k p
  rw [kq] at results
  have tests := results lower upper
  change ¬ ConstantRankBound q p (b.constantRank-1) ∧
    ¬ AlternatingRankBound q p (b.alternatingRank-1) ∧
    (b.zeroRank - (if q=20 then 2 else 1))*(q+2) < 2*p at tests
  have hc : b.constantRank ≤ r₀ := by
    by_cases h : b.constantRank ≤ r₀
    · exact h
    · exact False.elim (tests.1 (monoConstant q p r₀ _ (by omega) constant))
  have ha : b.alternatingRank ≤ r₁ := by
    by_cases h : b.alternatingRank ≤ r₁
    · exact h
    · exact False.elim (tests.2.1 (monoAlternating q p r₁ _ (by omega) alternating))
  have hz : b.zeroRank ≤ r₂ := by
    by_cases h : b.zeroRank ≤ r₂
    · exact h
    · have le : r₂ ≤ b.zeroRank - (if q=20 then 2 else 1) := by
        split <;> rename_i hq
        · have par := parity hq
          have vr : b.zeroRank=12 := by change (bounds q).zeroRank=12; rw [hq]; rfl
          omega
        · omega
      exact False.elim (Nat.not_le_of_gt tests.2.2
        (Nat.le_trans zero (Nat.mul_le_mul_right _ le)))
  have impossible : b.exterior < 1+b.constantRank+b.alternatingRank+b.zeroRank := facts.2.2.1
  omega

end Erdos552.QuotientSpectrum

#print axioms Erdos552.QuotientSpectrum.finite_rank_exclusion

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

namespace Erdos552.ExteriorSpectrum

private structure Ranks where
  const : Nat
  alt : Nat
  zero : Nat

private def ranks : Nat → Nat → Ranks
  | 14, 53 => ⟨18, 18, 7⟩
  | 14, 54 => ⟨18, 18, 7⟩
  | 14, 55 => ⟨18, 19, 7⟩
  | 14, 56 => ⟨18, 19, 7⟩
  | 14, 57 => ⟨18, 19, 8⟩
  | 14, 58 => ⟨19, 20, 8⟩
  | 14, 59 => ⟨19, 20, 8⟩
  | 14, 60 => ⟨19, 20, 8⟩
  | 14, 61 => ⟨19, 21, 8⟩
  | 16, 69 => ⟨13, 22, 8⟩
  | 16, 70 => ⟨13, 22, 8⟩
  | 16, 71 => ⟨13, 23, 8⟩
  | 16, 72 => ⟨13, 23, 8⟩
  | 16, 73 => ⟨13, 23, 10⟩
  | 16, 74 => ⟨13, 24, 10⟩
  | 16, 75 => ⟨13, 24, 10⟩
  | 16, 76 => ⟨13, 24, 10⟩
  | 16, 77 => ⟨13, 24, 10⟩
  | _, _ => ⟨0, 0, 0⟩

private def qAt (i : Fin 2) := 14+2*i.val
private def pAt (i : Fin 2) (j : Fin 9) := 53+16*i.val+j.val
abbrev H (q : Nat) := q*q+q+1
abbrev Lambda (q p : Nat) := 4*p-H q

abbrev ConstBound (q p r : Nat) : Prop :=
  H q ≤ r*q+p ∧ (q=16 ∨ (p-q-1)^2 ≤ r*(r*q+p-H q))
abbrev AltBound (q p r : Nat) : Prop :=
  3*p ≤ r*(q+4) ∧ p^2 ≤ r*(r*(q+4)-3*p)
abbrev ZeroBound (q p r : Nat) : Prop :=
  2*p ≤ r*(q+2) ∧ (q=14 ∨ r%2=0)

private def lowerNum (q p s a b c : Nat) :=
  let l := Lambda q p
  max ((q+1)*(s-2*q-2)*l)
    ((q*a+(q+4)*b+(q+2)*c+(q+1)^2)*l + 4*p*s - ((H q+4*p)*l + 16*p*(q+1)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem ranks_checked : ∀ (i : Fin 2) (j : Fin 9),
    let q := qAt i
    let p := pAt i j
    let v := ranks q p
    (v.const < 32 ∧ v.alt < 32 ∧ v.zero < 32) ∧
    ∀ r : Fin 32,
      (ConstBound q p r.val → v.const ≤ r.val) ∧
      (AltBound q p r.val → v.alt ≤ r.val) ∧
      (ZeroBound q p r.val → v.zero ≤ r.val) := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem exterior_checked : ∀ (i : Fin 2) (j : Fin 9) (z : Fin 106),
    let q := qAt i
    let p := pAt i j
    let s := z.val
    let l := Lambda q p
    let v := ranks q p
    let n := lowerNum q p s v.const v.alt v.zero
    2*q+2 ≤ s → s ≤ 6*q+9 → 16*p ≤ l*s → (q+1)*l ≤ 8*p →
      s*(s*(s-1)-8*p)*l^2 < n*(n-s*l) := by decide

/-- The exterior adjacency trace, together with the core rank bounds, excludes
quotient degree fourteen and sixteen in a two-exterior family of leave squares.
The argument uses only natural-number inequalities derived from the graph. -/
theorem exclude_fourteen_sixteen (q p s m a b c : Nat) (hq : q=14 ∨ q=16)
    (columns : 16*p ≤ Lambda q p*s) (positive : H q < 4*p)
    (nonnegDiag : (q+1)*Lambda q p ≤ 8*p)
    (outsideBounds : 2*q+2 ≤ s ∧ s ≤ 6*q+9)
    (const : ConstBound q p a) (alt : AltBound q p b) (zero : ZeroBound q p c)
    (extMin : (q+1)*(s-2*q-2) ≤ m)
    (energy : (q*a+(q+4)*b+(q+2)*c+(q+1)^2)*Lambda q p+4*p*s
      ≤ m*Lambda q p+((H q+4*p)*Lambda q p+16*p*(q+1)))
    (wedges : m*(m-s) ≤ s*(s*(s-1)-8*p)) : False := by
  let i : Fin 2 := ⟨(q-14)/2,by rcases hq with rfl|rfl <;> decide⟩
  have qi : qAt i = q := by rcases hq with rfl|rfl <;> rfl
  have pr : 53+16*i.val ≤ p ∧ p < 53+16*i.val+9 := by
    rcases hq with rfl|rfl
    · change 211 < 4*p at positive
      change 15*(4*p-211) ≤ 8*p at nonnegDiag
      change 53 ≤ p ∧ p < 62
      omega
    · change 273 < 4*p at positive
      change 17*(4*p-273) ≤ 8*p at nonnegDiag
      change 69 ≤ p ∧ p < 78
      omega
  let j : Fin 9 := ⟨p-(53+16*i.val),by omega⟩
  have pj : pAt i j=p := by change 53+16*i.val+(p-(53+16*i.val))=p; omega
  let v := ranks q p
  have bounds := ranks_checked i j
  dsimp only at bounds
  rw [qi,pj] at bounds
  have ca : v.const ≤ a := by
    by_cases h : a<32
    · exact ((bounds.2 ⟨a,h⟩).1 const)
    · have := bounds.1.1; change (ranks q p).const ≤ a; omega
  have ab : v.alt ≤ b := by
    by_cases h : b<32
    · exact ((bounds.2 ⟨b,h⟩).2.1 alt)
    · have := bounds.1.2.1; change (ranks q p).alt ≤ b; omega
  have ze : v.zero ≤ c := by
    by_cases h : c<32
    · exact ((bounds.2 ⟨c,h⟩).2.2 zero)
    · have := bounds.1.2.2; change (ranks q p).zero ≤ c; omega
  have sz : s<106 := by rcases hq with rfl|rfl <;> omega
  have test := exterior_checked i j ⟨s,sz⟩
  dsimp only at test
  rw [qi,pj] at test
  have impossible := test outsideBounds.1 outsideBounds.2 columns nonnegDiag
  let l := Lambda q p
  let n := lowerNum q p s v.const v.alt v.zero
  have rankLe := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left q ca) (Nat.mul_le_mul_left (q+4) ab)) (Nat.mul_le_mul_left (q+2) ze)) ((q+1)^2)
  have raw := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right l rankLe) (4*p*s)) energy
  have upper : n ≤ m*l := by
    apply Nat.max_le.mpr
    exact ⟨Nat.mul_le_mul_right l extMin, Nat.sub_le_of_le_add raw⟩
  have prod := Nat.mul_le_mul upper (Nat.sub_le_sub_right upper (s*l))
  have factor : (m*l)*(m*l-s*l) = (m*(m-s))*l^2 := by
    rw [← Nat.sub_mul]; grind only
  rw [factor] at prod
  have last := Nat.le_trans prod (Nat.mul_le_mul_right (l^2) wedges)
  exact Nat.not_lt_of_ge last impossible

end Erdos552.ExteriorSpectrum
#print axioms Erdos552.ExteriorSpectrum.exclude_fourteen_sixteen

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
