import E39IndexTwelveDeficit
import Mathlib.NumberTheory.Bertrand

namespace DenseSidon.MixedRadix.IndexTwelve

/-- A modulus 2^(j+1) excludes the first j positive quotient shells. -/
private theorem after_shell {j X Y q : ℕ} (strict : 2^Y<q)
    (fits : 2^(j+1)*q≤2^(labels X+labels Y)) : j<quotientBits X Y := by
  have lo : 2^(Y+j+1)<2^(labels X+labels Y) := calc
    _ = 2^(j+1)*2^Y := by rw [show Y+j+1=j+1+Y by omega,Nat.pow_add]
    _ < _ := Nat.mul_lt_mul_of_pos_left strict (by positivity)
    _ ≤ _ := fits
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lo
  unfold quotientBits
  omega

/-- At every high volume up to 288j+227, all physically possible lower
shells need at most the 2j bits saved by the two strengthened coefficients. -/
theorem tagged_window {j X Y q : ℕ} (hx : 24≤X) (hy : 12≤Y) (limit : X≤288*j+227)
    (strict : 2^Y<q) (fits : 2^(j+1)*q≤2^(labels X+labels Y)) : required X Y≤2*j := by
  have later := after_shell strict fits
  have overlap : Y+1≤labels X+labels Y := by unfold quotientBits at later; omega
  have id := deficit_exact hx hy overlap
  omega

/-- The first integer volume outside this uniform window is arithmetically
sharp for every j. The next allowed shell needs 2j+1, exactly one more bit. -/
theorem first_obstruction (j : ℕ) :
    quotientBits (288*j+228) (204*j+156)=j+1 ∧
    required (288*j+228) (204*j+156)=2*j+1 ∧
    residue (288*j+228)=0 ∧ residue (204*j+156)=0 := by
  unfold quotientBits required residue labels deletions
  omega

/-- Both odd residue quotients really can fit the arithmetic low-overlap
test at that abstract pair: q=2^Y+1 is odd and strictly above 2^Y. -/
theorem first_low_fits (j : ℕ) :
    let X := 288*j+228
    let Y := 204*j+156
    let q := 2^Y+1
    2^Y<q ∧ q%2=1 ∧ 2^(j+1)*q≤2^(labels X+labels Y) := by
  dsimp only
  let Y := 204*j+156
  have labelSum : labels (288*j+228)+labels Y=(j+1)+(Y+1) := by unfold labels Y; omega
  have even : 2^Y%2=0 := by
    have y : 0<Y := by unfold Y; omega
    exact Nat.mod_eq_zero_of_dvd (by
      refine ⟨2^(Y-1),?_⟩
      conv_lhs => rw [show Y=(Y-1)+1 by omega,Nat.pow_succ,Nat.mul_comm])
  refine ⟨by omega,by change (2^Y+1)%2=1; omega,?_⟩
  change 2^(j+1)*(2^Y+1)≤2^(labels (288*j+228)+labels Y)
  rw [labelSum,Nat.pow_add 2 (j+1) (Y+1)]
  apply Nat.mul_le_mul_left
  have yp : 0<2^Y := Nat.two_pow_pos Y
  have step : 2^Y+1 ≤ 2^Y*2 := by omega
  simpa only [Y, Nat.pow_succ] using step

/-- A baseline bound on every row and the residue saving on each nonempty
hard row imply the original deletion budget uniformly through the window. -/
theorem tagged_charge {j X Y q C : ℕ} (hx : 24≤X) (hy : 12≤Y) (limit : X≤288*j+227)
    (base : C*2^X≤2^(2*(labels X+labels Y))) (strict : 2^Y<q)
    (extra : 0<required X Y → 0<C → 2^(j+1)*q≤2^(labels X+labels Y) ∧
      C*2^X*2^(2*j)≤2^(2*(labels X+labels Y))) :
    C≤2^(deletions X) := by
  by_cases empty : C=0
  · simp [empty]
  apply sufficient (Y := Y)
  by_cases easy : required X Y=0
  · simpa only [easy,pow_zero,mul_one] using base
  obtain ⟨fit,save⟩ := extra (by omega) (by omega)
  have bits := tagged_window hx hy limit strict fit
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) bits)).trans save


/-- The sharp row also admits a prime lower modulus by Bertrand's theorem. -/
theorem first_prime_fits (j : ℕ) :
    let X := 288*j+228
    let Y := 204*j+156
    ∃ q : ℕ, q.Prime ∧ 2^Y<q ∧ 2^(j+1)*q≤2^(labels X+labels Y) := by
  dsimp only
  let Y := 204*j+156
  obtain ⟨q,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^Y) (by positivity)
  refine ⟨q,prime,lo,?_⟩
  have labelSum : labels (288*j+228)+labels Y=(j+1)+(Y+1) := by unfold labels Y; omega
  change 2^(j+1)*q≤2^(labels (288*j+228)+labels Y)
  rw [labelSum,Nat.pow_add 2 (j+1) (Y+1),Nat.pow_succ 2 Y]
  exact Nat.mul_le_mul_left _ (by simpa only [Nat.mul_comm 2 (2^Y)] using hi)

/-- Exact largest universal window of the integer row test, even when its
low modulus must be prime. It does not require all such rows in one schedule. -/
theorem exact_window_iff (j K : ℕ) :
    (∀ X Y q : ℕ, 24≤X → 12≤Y → X≤K → q.Prime → 2^Y<q →
      2^(j+1)*q≤2^(labels X+labels Y) → required X Y≤2*j) ↔ K≤288*j+227 := by
  constructor
  · intro all
    by_contra! greater
    obtain ⟨q,p,lo,fit⟩ := first_prime_fits j
    have b := all (288*j+228) (204*j+156) q (by omega) (by omega) (by omega) p lo fit
    have req := (first_obstruction j).2.1
    omega
  · intro limit X Y q hx hy below _ strict fit
    exact tagged_window hx hy (below.trans limit) strict fit

/-- At label rate 5/12 the leading exponent paid by a universal tag with
at least 2j bits cannot exceed 12/29 in this fixed-window calculation. -/
theorem compensated_window {X j : ℕ} (limit : X≤288*j+227) :
    29*(5*X)≤12*(12*(X+2*j))+227 := by omega

end DenseSidon.MixedRadix.IndexTwelve
#print axioms DenseSidon.MixedRadix.IndexTwelve.tagged_window
#print axioms DenseSidon.MixedRadix.IndexTwelve.first_obstruction
#print axioms DenseSidon.MixedRadix.IndexTwelve.first_low_fits
#print axioms DenseSidon.MixedRadix.IndexTwelve.tagged_charge
#print axioms DenseSidon.MixedRadix.IndexTwelve.first_prime_fits
#print axioms DenseSidon.MixedRadix.IndexTwelve.exact_window_iff
#print axioms DenseSidon.MixedRadix.IndexTwelve.compensated_window
