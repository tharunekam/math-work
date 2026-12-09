import E39TaggedVolumeWindow

namespace DenseSidon.MixedRadix.IndexTwelve

/-- A single additional product modulus of relative size 2^j removes j low
quotient bits, while the high quotient keeps its original range. -/
theorem one_digit_window {j X Y q : ℕ} (hx : 24≤X) (hy : 12≤Y) (limit : X≤204*j+227)
    (strict : 2^Y<q) (fits : 2^(j+1)*q≤2^(labels X+labels Y)) : required X Y≤j := by
  have pow : 2^(Y+j+1)<2^(labels X+labels Y) := calc
    _ = 2^(j+1)*2^Y := by rw [show Y+j+1=j+1+Y by omega,Nat.pow_add]
    _ < _ := Nat.mul_lt_mul_of_pos_left strict (by positivity)
    _ ≤ _ := fits
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp pow
  have id := deficit_exact hx hy (by omega : Y+1≤labels X+labels Y)
  unfold quotientBits at id
  omega

theorem one_digit_first_obstruction (j : ℕ) :
    quotientBits (204*j+228) (144*j+156)=j+1 ∧
    required (204*j+228) (144*j+156)=j+1 ∧
    residue (204*j+228)=0 ∧ residue (144*j+156)=0 := by
  unfold quotientBits required residue labels deletions
  omega

theorem one_digit_exact_window (j K : ℕ) :
    (∀ X Y q : ℕ, 24≤X → 12≤Y → X≤K → q.Prime → 2^Y<q →
      2^(j+1)*q≤2^(labels X+labels Y) → required X Y≤j) ↔ K≤204*j+227 := by
  constructor
  · intro all
    by_contra! greater
    let Y:=144*j+156
    have labelSum : labels (204*j+228)+labels Y=(j+1)+(Y+1) := by unfold labels Y; omega
    obtain ⟨q,p,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^Y) (by positivity)
    have fit : 2^(j+1)*q≤2^(labels (204*j+228)+labels Y) := by
      rw [labelSum,Nat.pow_add 2 (j+1) (Y+1),Nat.pow_succ 2 Y]
      exact Nat.mul_le_mul_left _ (by simpa only [Nat.mul_comm 2 (2^Y)] using hi)
    have b := all (204*j+228) Y q (by omega) (by unfold Y; omega) (by omega) p lo fit
    have req := (one_digit_first_obstruction j).2.1
    change required (204*j+228) (144*j+156)≤j at b
    omega
  · intro limit X Y q hx hy before _ strict fit
    exact one_digit_window hx hy (before.trans limit) strict fit

/-- The finite endpoint slope supplied by the one-stream expense is 17/41.
This records the cost in volume units, prior to an all-cutoff construction. -/
theorem one_digit_compensation {X j : ℕ} (window : X≤204*j+227) :
    41*(5*X)≤12*(17*(X+j))+227 := by omega

theorem one_digit_critical_comparison :
    Real.sqrt 2-1<(17:ℝ)/41 ∧ (17:ℝ)/41<5/12 := by
  constructor
  · have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have s := Real.sqrt_nonneg (2:ℝ)
    by_contra! h
    have nonneg : 0≤(Real.sqrt 2-(58:ℝ)/41)*(Real.sqrt 2+(58:ℝ)/41) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  · norm_num

end DenseSidon.MixedRadix.IndexTwelve
#print axioms DenseSidon.MixedRadix.IndexTwelve.one_digit_window
#print axioms DenseSidon.MixedRadix.IndexTwelve.one_digit_first_obstruction
#print axioms DenseSidon.MixedRadix.IndexTwelve.one_digit_exact_window
#print axioms DenseSidon.MixedRadix.IndexTwelve.one_digit_compensation
#print axioms DenseSidon.MixedRadix.IndexTwelve.one_digit_critical_comparison
