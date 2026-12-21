import Mathlib.Tactic

namespace DenseSidon.MixedRadix.IndexTwelve

/-- At registered index twelve the requested exponent is 5/12. -/
def labels (v : ℕ) : ℕ := 5*v/12-1
def deletions (v : ℕ) : ℕ := 5*v/12-8
def residue (v : ℕ) : ℕ := (5*v)%12

/-- Available upper exponent of the lower signed quotient after doubling
the modulus. The actual integer quotient may be smaller. -/
def quotientBits (X Y : ℕ) : ℕ := labels X+labels Y-(Y+1)

/-- Additional binary saving required of this individual row. -/
def required (X Y : ℕ) : ℕ := 2*(labels X+labels Y)-(X+deletions X)

private theorem label_balance {v : ℕ} (hv : 12≤v) :
    12*labels v+12+residue v=5*v := by
  have qr := Nat.div_add_mod (5*v) 12
  unfold labels residue
  omega

private theorem deletion_balance {v : ℕ} (hv : 24≤v) :
    12*deletions v+96+residue v=5*v := by
  have qr := Nat.div_add_mod (5*v) 12
  unfold deletions residue
  omega

/-- Exact integer correction for the two floor residues, with no asymptotic
error. A row outside the positive part has the required exponent already. -/
theorem deficit_exact {X Y : ℕ} (hx : 24≤X) (hy : 12≤Y)
    (overlap : Y+1 ≤ labels X+labels Y) :
    84*required X Y =
      X-(120*quotientBits X Y+17*residue X+24*residue Y+24) := by
  have a := label_balance (v:=X) (by omega)
  have b := label_balance hy
  have d := deletion_balance hx
  unfold required quotientBits
  omega

/-- Only a narrow interval of smaller heights can require additional arithmetic.
Every extra bit available for the lower quotient decreases the numerator of the
necessary saving by exactly 120. -/
theorem critical_band {X Y : ℕ} (hx : 24≤X) (hy : 12≤Y)
    (overlap : Y+1 ≤ labels X+labels Y) (hard : 0<required X Y) :
    7*X < 10*Y+48 ∧ 7*Y+36+12*quotientBits X Y ≤ 5*X ∧
    120*quotientBits X Y+24 < X := by
  have a := label_balance (v:=X) (by omega)
  have b := label_balance hy
  have d := deletion_balance hx
  unfold required quotientBits at *
  omega

/-- Every odd modulus larger than one lies strictly above the lower dyadic
endpoint of its octave. -/
theorem odd_strict_dyadic {q : ℕ} (odd : Nat.Coprime 2 q) (large : 1<q) :
    2^(q.log2)<q := by
  have lo := Nat.log2_self_le (show q≠0 by omega)
  by_contra! hi
  have same : 2^(q.log2)=q := by omega
  cases h : q.log2 with
  | zero => rw [h] at same; simp at same; omega
  | succ n =>
    have div : 2∣q := by
      refine ⟨2^n,?_⟩
      rw [←same,h,Nat.pow_succ,Nat.mul_comm]
    have common := Nat.dvd_gcd (dvd_refl 2) div
    change Nat.gcd 2 q=1 at odd
    rw [odd] at common
    norm_num at common

/-- For actual nontrivial odd prime blocks the modulus strictly exceeds the
left endpoint of its binary octave. The zero-bit shell therefore cannot occur. -/
theorem strict_overlap {q X Y : ℕ} (strict : 2^Y<q)
    (fits : 2*q ≤ 2^(labels X+labels Y)) :
    Y+2 ≤ labels X+labels Y := by
  have h : 2^(Y+1) < 2^(labels X+labels Y) := calc
    _ = (2^Y)*2 := Nat.pow_succ _ _
    _ < q*2 := Nat.mul_lt_mul_of_pos_right strict (by decide)
    _ = 2*q := Nat.mul_comm _ _
    _ ≤ _ := fits
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
  omega

/-- On the first physical shell the parity-reduced lower quotient has absolute
value exactly one whenever nonzero. -/
theorem first_shell_unit {q X Y : ℕ} (strict : 2^Y<q)
    (fits : 2*q ≤ 2^(labels X+labels Y)) (shell : quotientBits X Y=1) :
    2^(labels X+labels Y)/(2*q)=1 := by
  have overlap := strict_overlap strict fits
  unfold quotientBits at shell
  have same : labels X+labels Y=Y+2 := by omega
  have hp : 0<2^Y := Nat.two_pow_pos Y
  have qp : 0<2*q := by omega
  have low : 1 ≤ 2^(labels X+labels Y)/(2*q) :=
    (Nat.le_div_iff_mul_le qp).mpr (by simpa using fits)
  have high : 2^(labels X+labels Y)/(2*q)<2 := by
    apply (Nat.div_lt_iff_lt_mul qp).mpr
    rw [same,Nat.pow_succ,Nat.pow_succ]
    omega
  omega

/-- In a physical row the largest possible saving is at most (X-144)/84,
with a further exact correction for every additional quotient bit and residue. -/
theorem physical_upper {q X Y : ℕ} (hx : 24≤X) (hy : 12≤Y)
    (strict : 2^Y<q) (fits : 2*q ≤ 2^(labels X+labels Y)) :
    84*required X Y ≤ X-144 := by
  have lo := strict_overlap strict fits
  have e := deficit_exact hx hy (by omega : Y+1 ≤ labels X+labels Y)
  unfold quotientBits at e
  omega

/-- The integer estimate is sharp on infinitely many first-shell volume pairs.
This sharpness concerns the counting test, without asserting actual collisions. -/
theorem sharp_first_shell (n : ℕ) :
    quotientBits (144+84*n) (96+60*n)=1 ∧
    required (144+84*n) (96+60*n)=n := by
  unfold quotientBits required labels deletions
  omega

/-- Extra height-dependent bits absorb the cost of moving from a stage endpoint
to every integer cutoff. Their precise effect on the row test is explicit. -/
def liftedQuotient (X Y P T : ℕ) : ℕ := labels X+P+(labels Y+T)-(Y+1)
def liftedRequired (X Y P T : ℕ) : ℕ := 2*(labels X+P+(labels Y+T))-(X+(deletions X+P))

theorem lifted_deficit {X Y P T : ℕ} (hx : 24≤X) (hy : 12≤Y)
    (overlap : Y+1 ≤ labels X+P+(labels Y+T)) :
    84*liftedRequired X Y P T = X+204*P+288*T-
      (120*liftedQuotient X Y P T+17*residue X+24*residue Y+24) := by
  have a := label_balance (v:=X) (by omega)
  have b := label_balance hy
  have d := deletion_balance hx
  unfold liftedRequired liftedQuotient
  omega

/-- Least nonnegative bonus making the full endpoint and prime-count exponent
inequality hold, including the residue of 5X modulo twelve. -/
def stageBonus (X k w : ℕ) : ℕ := (10*k+67+29*w+residue X)/12

theorem stage_bonus_iff {X k w P : ℕ} (hx : 24≤X) :
    5*(X+2*k+4+w) ≤ 12*(labels X+P-2-2*w) ↔ stageBonus X k w ≤ P := by
  have bal := label_balance (v:=X) (by omega)
  unfold stageBonus
  omega

/-- The minimal height bonus attains the exact registered exponent, conditional
on the supply of surviving labels. This includes every cutoff in the next stage. -/
theorem registered_stage_minimal {X k w P N A : ℕ} (hx : 24≤X)
    (bonus : stageBonus X k w ≤ P)
    (ceiling : N ≤ 2^(X+2*k+4+w)) (labelCost : labels X+P ≤ 2^(2*w))
    (supply : 2^(labels X+P-2) ≤ (labels X+P)*A) : N^10 ≤ A^24 := by
  let L := labels X+P
  have ex : 5*(X+2*k+4+w) ≤ 12*(L-2-2*w) := (stage_bonus_iff hx).mpr bonus
  have room : 2*w+2 ≤ L := by omega
  have canceled : 2^(L-2-2*w)*2^(2*w) ≤ A*2^(2*w) := calc
    _ = 2^(L-2) := by rw [←Nat.pow_add]; congr 1; omega
    _ ≤ L*A := supply
    _ ≤ 2^(2*w)*A := Nat.mul_le_mul_right _ labelCost
    _ = _ := Nat.mul_comm _ _
  have count := Nat.le_of_mul_le_mul_right canceled (Nat.two_pow_pos _)
  have five : N^5 ≤ A^12 := calc
    _ ≤ (2^(X+2*k+4+w))^5 := Nat.pow_le_pow_left ceiling _
    _ = 2^(5*(X+2*k+4+w)) := by rw [←Nat.pow_mul,Nat.mul_comm]
    _ ≤ 2^(12*(L-2-2*w)) := Nat.pow_le_pow_right (by decide : 0<2) ex
    _ = (2^(L-2-2*w))^12 := by rw [Nat.mul_comm,Nat.pow_mul]
    _ ≤ A^12 := Nat.pow_le_pow_left count _
  simpa only [←pow_mul] using Nat.pow_le_pow_left five 2

/-- Four bits per height index are a convenient sufficient bonus at all k≥16. -/
theorem registered_stage {X k w N A : ℕ} (hx : 24≤X) (hk : 16≤k) (width : w≤k+1)
    (ceiling : N ≤ 2^(X+2*k+4+w)) (labelCost : labels X+4*k ≤ 2^(2*w))
    (supply : 2^(labels X+4*k-2) ≤ (labels X+4*k)*A) :
    N^10 ≤ A^24 := by
  apply registered_stage_minimal hx _ ceiling labelCost supply
  have rem : residue X < 12 := Nat.mod_lt _ (by decide)
  unfold stageBonus
  omega

/-- Exact denominator-cleared balance for an arbitrary rational label rate
a/b, signed row surplus S, seven-bit reserve, and independent height bonuses.
For index twelve, a=5 and b=12 give the coefficients 84,120,17,24. -/
theorem rational_balance {a b X Y L M P T Q S rx ry : ℤ}
    (high : b*(L+1)+rx=a*X) (low : b*(M+1)+ry=a*Y)
    (quotient : Q=L+P+M+T-Y-1) (surplus : S=L+P+2*(M+T)-X+7) :
    b*(b-a)*S+b^2*X+2*a*b*Q+(a+b)*rx+2*b*ry+10*a*b =
      (a^2+2*a*b)*X+b*(a+b)*P+2*b^2*T+4*b^2 := by
  rw [quotient,surplus]
  linear_combination (a+b)*high+2*b*low

/-- For the registered rate (t-2)/(2t), the leading numerator of the
additional exponent is t²-12t+4 and its denominator is 2t(t+2). -/
theorem registered_coefficients (t : ℤ) :
    (t-2)^2+2*(t-2)*(2*t)-(2*t)^2=t^2-12*t+4 ∧
    (2*t)*(2*t-(t-2))=2*t*(t+2) := by
  constructor <;> ring

/-- A bound on the distinct prime owners of collision witnesses can be substituted directly
into the original row budget with precisely the stated binary saving. -/
theorem sufficient {X Y charge : ℕ}
    (saving : charge*2^X*2^(required X Y) ≤ 2^(2*(labels X+labels Y))) :
    charge ≤ 2^(deletions X) := by
  have ex : 2*(labels X+labels Y) ≤ deletions X+X+required X Y := by
    unfold required
    omega
  have power := Nat.pow_le_pow_right (by decide : 0<2) ex
  rw [Nat.pow_add 2 (deletions X+X) (required X Y),Nat.pow_add 2 (deletions X) X] at power
  exact Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right (saving.trans power) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

end DenseSidon.MixedRadix.IndexTwelve
#print axioms DenseSidon.MixedRadix.IndexTwelve.deficit_exact
#print axioms DenseSidon.MixedRadix.IndexTwelve.critical_band
#print axioms DenseSidon.MixedRadix.IndexTwelve.odd_strict_dyadic
#print axioms DenseSidon.MixedRadix.IndexTwelve.strict_overlap
#print axioms DenseSidon.MixedRadix.IndexTwelve.first_shell_unit
#print axioms DenseSidon.MixedRadix.IndexTwelve.physical_upper
#print axioms DenseSidon.MixedRadix.IndexTwelve.sharp_first_shell
#print axioms DenseSidon.MixedRadix.IndexTwelve.lifted_deficit
#print axioms DenseSidon.MixedRadix.IndexTwelve.stage_bonus_iff
#print axioms DenseSidon.MixedRadix.IndexTwelve.registered_stage_minimal
#print axioms DenseSidon.MixedRadix.IndexTwelve.registered_stage
#print axioms DenseSidon.MixedRadix.IndexTwelve.rational_balance
#print axioms DenseSidon.MixedRadix.IndexTwelve.registered_coefficients
#print axioms DenseSidon.MixedRadix.IndexTwelve.sufficient
