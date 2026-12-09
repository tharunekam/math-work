import E39OddPrimeWitness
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

/-- A bound on the distinct surviving witness owners can be substituted directly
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
#print axioms DenseSidon.MixedRadix.IndexTwelve.strict_overlap
#print axioms DenseSidon.MixedRadix.IndexTwelve.first_shell_unit
#print axioms DenseSidon.MixedRadix.IndexTwelve.physical_upper
#print axioms DenseSidon.MixedRadix.IndexTwelve.sharp_first_shell
#print axioms DenseSidon.MixedRadix.IndexTwelve.sufficient
