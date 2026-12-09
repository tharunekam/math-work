import Init.Data.Rat.Lemmas
import Prime41LogEnclosuresIntegerRotation
import Prime41LogEnclosuresEndpoints

set_option exponentiation.threshold 5612834

/- The only analytic interface is order comparison of two fractions with positive
   denominators.  Indexing shifts by Int covers every signed power of two. -/
namespace Erdos1052.Prime41LogEnclosures.RationalTransfer

variable {R : Type} (q : Nat → Nat → R) (le lt : R → R → Prop)

def signed (h v : Nat) : Int → R
  | .ofNat i => q (h*41^v*2^i) 1
  | .negSucc j => q (h*41^v) (2^(j+1))

def admitted (h v : Nat) (z : Int) : Prop :=
  le (q (2^761-1) (2^761)) (signed q h v z) ∧
  le (signed q h v z) (q 100006 100000)

variable (order : ∀ a b c d, 0 < b → 0 < d → (le (q a b) (q c d) ↔ a*d ≤ c*b))

include order

private theorem from_fraction {h v i j : Nat}
    (hw : le (q (2^761-1) (2^761)) (q (h*41^v*2^i) (2^j)) ∧
      le (q (h*41^v*2^i) (2^j)) (q 100006 100000)) : ClosedEulerShift h v i j := by
  have lo := (order (2^761-1) (2^761) (h*41^v*2^i) (2^j) (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))).mp hw.1
  have hi := (order (h*41^v*2^i) (2^j) 100006 100000 (Nat.pow_pos (by decide)) (by decide)).mp hw.2
  exact ⟨by simpa only [Nat.mul_comm (h*41^v*2^i) (2^761)] using lo,
    by simpa only [Nat.mul_comm (h*41^v*2^i) 100000] using hi⟩

private theorem excludes (h v : Nat) (hn : ∀ i j, ¬ ClosedEulerShift h v i j) (z : Int) :
    ¬admitted q le h v z := by
  intro hw
  cases z with
  | ofNat i => exact hn i 0 (from_fraction q le order (by simpa [admitted,signed] using hw))
  | negSucc j => exact hn 0 (j+1) (from_fraction q le order (by simpa [admitted,signed] using hw))

/-- Transfer the no-earlier results to every exact order embedding of positive-denominator fractions. -/
theorem first_bounds (v : Nat) (z : Int) :
    (1 ≤ v → v < 1047649 → ¬admitted q le 1 v z) ∧
    (v < 806816 → ¬admitted q le 5 v z) :=
  ⟨fun hp h => excludes q le order 1 v (no_earlier_one hp h) z,
    fun h => excludes q le order 5 v (no_earlier_five h) z⟩

omit order

variable (strict : ∀ a b c d, 0 < b → 0 < d → (lt (q a b) (q c d) ↔ a*d < c*b))

include strict

private theorem hit_fraction {h v j:Nat}
    (lo : 100005*2^j < 100000*(h*41^v)) (hi : 100000*(h*41^v) < 100006*2^j) :
    lt (q 100005 100000) (q (h*41^v) (2^j)) ∧
    lt (q (h*41^v) (2^j)) (q 100006 100000) := by
  constructor
  · apply (strict 100005 100000 (h*41^v) (2^j) (by decide) (Nat.pow_pos (by decide))).2
    simpa only [Nat.mul_comm (h*41^v) 100000] using lo
  · apply (strict (h*41^v) (2^j) 100006 100000 (Nat.pow_pos (by decide)) (by decide)).2
    simpa only [Nat.mul_comm (h*41^v) 100000] using hi

theorem strict_hit_one :
    lt (q 100005 100000) (signed q 1 1047649 (-5612834)) ∧
    lt (signed q 1 1047649 (-5612834)) (q 100006 100000) := by
  exact hit_fraction q lt strict (h:=1) (v:=1047649) (j:=5612834)
    (by simpa only [Nat.one_mul] using endpoint_one.2.1)
    (by simpa only [Nat.one_mul] using endpoint_one.2.2)

theorem strict_hit_five :
    lt (q 100005 100000) (signed q 5 806816 (-4322561)) ∧
    lt (signed q 5 806816 (-4322561)) (q 100006 100000) :=
  hit_fraction q lt strict (h:=5) (v:=806816) (j:=4322561) endpoint_five.2.1 endpoint_five.2.2


omit strict

private def frac (a b : Nat) : Rat := (a:Rat)/(b:Rat)

private theorem fraction_lt (a b c d:Nat) (hb:0<b) (hd:0<d) :
    frac a b < frac c d ↔ a*d < c*b := by
  have pb : 0 < (b:Rat) := Rat.natCast_lt_natCast.mpr hb
  have pd : 0 < (d:Rat) := Rat.natCast_lt_natCast.mpr hd
  have pos := Rat.mul_pos pb pd
  have left : frac a b * ((b:Rat)*d) = (a:Rat)*d := by
    unfold frac
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pb)]
  have right : frac c d * ((b:Rat)*d) = (c:Rat)*b := by
    unfold frac
    rw [Rat.mul_comm (b:Rat) d, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pd)]
  rw [← Rat.mul_lt_mul_right pos, left, right, ← Rat.natCast_mul, ← Rat.natCast_mul,
    Rat.natCast_lt_natCast]

private theorem fraction_le (a b c d:Nat) (hb:0<b) (hd:0<d) :
    frac a b ≤ frac c d ↔ a*d ≤ c*b := by
  rw [← Rat.not_lt, fraction_lt c d a b hd hb, Nat.not_lt]

private theorem signed_eq (h v:Nat) (z:Int) :
    signed frac h v z = (2:Rat)^z * ((h:Rat)*(41:Rat)^v) := by
  cases z with
  | ofNat i =>
    simp only [signed,frac,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat,
      Rat.div_def]
    have inv1 : (1:Rat)⁻¹=1 := by decide +kernel
    rw [inv1,Rat.mul_one]
    change ((h:Rat)*41^v)*2^i = (2:Rat)^((i:Nat):Int)*_
    rw [Rat.zpow_natCast, Rat.mul_comm]
  | negSucc j =>
    simp only [signed,frac,Int.negSucc_eq,Rat.zpow_neg,← Int.natCast_add_one,Rat.zpow_natCast,
      Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def]
    rw [Rat.mul_comm]

private theorem numeric_bottom : frac (2^761-1) (2^761) = 1 - 1/(2:Rat)^761 := by decide +kernel

def in_closed_euler (h v:Nat) (z:Int) : Prop :=
  1-1/(2:Rat)^761 ≤ (2:Rat)^z*((h:Rat)*(41:Rat)^v) ∧
  (2:Rat)^z*((h:Rat)*(41:Rat)^v) ≤ 100006/100000

private theorem admitted_iff (h v:Nat) (z:Int) :
    admitted frac (·≤·) h v z ↔ in_closed_euler h v z := by
  unfold admitted in_closed_euler
  rw [numeric_bottom,signed_eq]
  rfl

theorem rational_bounds (v:Nat) (z:Int) :
    (1 ≤ v → v < 1047649 → ¬ in_closed_euler 1 v z) ∧
    (v < 806816 → ¬ in_closed_euler 5 v z) := by
  simpa only [admitted_iff] using first_bounds frac (·≤·) fraction_le v z

/-- The sharp positive-exponent witness lies strictly above 1.00005. -/
theorem rational_strict_hit_one :
    (100005:Rat)/100000 < (2:Rat)^(-5612834:Int)*(41:Rat)^1047649 ∧
    (2:Rat)^(-5612834:Int)*(41:Rat)^1047649 < 100006/100000 := by
  simpa only [signed_eq, frac, Rat.natCast_ofNat, Rat.one_mul] using strict_hit_one frac (·<·) fraction_lt

/-- The sharp factor-five witness lies strictly above 1.00005. -/
theorem rational_strict_hit_five :
    (100005:Rat)/100000 < (2:Rat)^(-4322561:Int)*(5*(41:Rat)^806816) ∧
    (2:Rat)^(-4322561:Int)*(5*(41:Rat)^806816) < 100006/100000 := by
  simpa only [signed_eq, frac, Rat.natCast_ofNat] using strict_hit_five frac (·<·) fraction_lt

theorem least_rational_one :
    in_closed_euler 1 1047649 (-5612834) ∧
    ∀ (v:Nat) (z:Int), 1 ≤ v → in_closed_euler 1 v z → 1047649 ≤ v := by
  constructor
  · have L : 1-1/(2:Rat)^761 ≤ 100005/100000 := by decide +kernel
    have h := Rat.le_trans L (Rat.le_of_lt rational_strict_hit_one.1)
    simpa only [in_closed_euler,Rat.natCast_ofNat,Rat.one_mul] using And.intro h (Rat.le_of_lt rational_strict_hit_one.2)
  · exact fun v z hp hw => Nat.le_of_not_lt (fun h => (rational_bounds v z).1 hp h hw)

theorem least_rational_five :
    in_closed_euler 5 806816 (-4322561) ∧
    ∀ (v:Nat) (z:Int), in_closed_euler 5 v z → 806816 ≤ v := by
  constructor
  · have L : 1-1/(2:Rat)^761 ≤ 100005/100000 := by decide +kernel
    exact ⟨Rat.le_trans L (Rat.le_of_lt rational_strict_hit_five.1), Rat.le_of_lt rational_strict_hit_five.2⟩
  · exact fun v z hw => Nat.le_of_not_lt (fun h => (rational_bounds v z).2 h hw)

#print axioms rational_strict_hit_one
#print axioms rational_strict_hit_five
#print axioms rational_bounds
#print axioms least_rational_one
#print axioms least_rational_five
end Erdos1052.Prime41LogEnclosures.RationalTransfer
