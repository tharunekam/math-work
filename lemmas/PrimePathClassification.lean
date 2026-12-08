import PrimePathAllExponents
import PrimePathFour
import PrimePathTwo

/-! Classification of the formal single-path Euler identity. This theorem
starts with the product identity and the primality property of the path.
Identification of which components of a unitary perfect number meet
these hypotheses is a separate number-theoretic step. -/

namespace PrimePathClassification

open BranchPathGain BranchPathTail PrimePathBarrier PrimePathCyclotomic

/-- A path realizes the cyclotomic ratio at scale X=2^L. -/
def Realized (L q : Nat) : Prop :=
  let X := 2 ^ L
  ∃ ss : List Step, AllVertices NoProperDivisor (2 * X - 1) ss ∧
    eulerNumerator (2 * X - 1) ss * (X ^ q + 1) =
      eulerDenominator (2 * X - 1) ss * ((X + 1) * X ^ (q - 1))

/-- The four exhibited paths use vertices 3; 3,11; 3,11,43; and 7,13. -/
private theorem good_literal (p : Nat) (h : ∀ d : Fin p, 1 < d.val → ¬ d.val ∣ p) :
    NoProperDivisor p := by
  intro d hd hl
  exact h ⟨d,hl⟩ hd

private theorem three_good : NoProperDivisor 3 := good_literal 3 (by decide)
private theorem seven_good : NoProperDivisor 7 := good_literal 7 (by decide)
private theorem eleven_good : NoProperDivisor 11 := good_literal 11 (by decide)
private theorem thirteen_good : NoProperDivisor 13 := good_literal 13 (by decide)
private theorem fortythree_good : NoProperDivisor 43 := good_literal 43 (by decide)

private theorem exhibits : Realized 1 3 ∧ Realized 1 5 ∧ Realized 1 7 ∧ Realized 2 3 := by
  refine ⟨⟨[],three_good,by decide⟩,⟨[⟨1,0⟩],⟨three_good,eleven_good⟩,by decide⟩,
    ⟨[⟨1,0⟩,⟨1,0⟩],⟨three_good,eleven_good,fortythree_good⟩,by decide⟩,
    ⟨[⟨0,0⟩],⟨seven_good,thirteen_good⟩,by decide⟩⟩

/-- For positive q the required product at X=2 lies strictly below 3/2.
If q≥9 it is at least 256/171. -/
private theorem x_two_large {q : Nat} (hq : 9 ≤ q) : ¬ Realized 1 q := by
  intro witnessed
  obtain ⟨ss,hall,h⟩ := witnessed
  let n := eulerNumerator 3 ss
  let d := eulerDenominator 3 ss
  let y := 2 ^ (q - 1)
  have pos : 0 < d := euler_den_pos ss (by decide)
  have power : 2 ^ q = 2 * y := by
    calc
      _ = 2 ^ ((q - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = _ := Nat.pow_add_one'
  have low : 256 ≤ y := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 8 ≤ q-1)
  change n * (2 ^ q + 1) = d * (3 * y) at h
  rw [power] at h
  rcases PrimePathTwo.gap_at_three ss hall with small | large
  · change n * 171 < d * 256 at small
    have lower : 256 * (2*y+1) ≤ (3*y)*171 := by omega
    have absurd : n * (2*y+1) * 171 < d * (3*y) * 171 := by
      calc
        _ = n * 171 * (2*y+1) := by ac_rfl
        _ < d * 256 * (2*y+1) := Nat.mul_lt_mul_of_pos_right small (Nat.succ_pos _)
        _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d lower
    rw [h] at absurd
    exact (Nat.lt_irrefl _ absurd)
  · change d*3 ≤ n*2 at large
    have npos : 0 < n := by omega
    have infeas := Nat.mul_le_mul_right y large
    have swap : n * 2 * y + n = d * 3 * y := by
      simpa only [Nat.mul_add, Nat.mul_one,Nat.mul_assoc] using h
    omega

/-- For q≥5 the required product at X=4 is at least 256/205. -/
private theorem x_four_large {q : Nat} (hq : 5 ≤ q) : ¬ Realized 2 q := by
  intro witnessed
  obtain ⟨ss,hall,h⟩ := witnessed
  let n := eulerNumerator 7 ss
  let d := eulerDenominator 7 ss
  let y := 4 ^ (q-1)
  have low : 256 ≤ y := Nat.pow_le_pow_right (n:=4) (by decide) (by omega : 4 ≤ q-1)
  have power : 4 ^ q = 4*y := by
    calc
      _ = 4 ^ ((q-1)+1) := congrArg (4 ^ ·) (by omega)
      _ = _ := Nat.pow_add_one'
  change n * (4 ^ q + 1) = d * (5*y) at h
  rw [power] at h
  have small : n * 205 < d * 256 := PrimePathFour.below_fifth ss hall
  have lower : 256 * (4*y+1) ≤ (5*y)*205 := by omega
  have absurd : n * (4*y+1) * 205 < d * (5*y) * 205 := by
    calc
      _ = n * 205 * (4*y+1) := by ac_rfl
      _ < d * 256 * (4*y+1) := Nat.mul_lt_mul_of_pos_right small (Nat.succ_pos _)
      _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left d lower
  rw [h] at absurd
  exact Nat.lt_irrefl _ absurd

/-- For positive L and odd q≥3 these are exactly the four parameter pairs
admitting the product identity, even when edges may have side factors. -/
theorem classified {L q : Nat} (hL : 1 ≤ L) (hq : 3 ≤ q) (oddq : q % 2 = 1) :
    Realized L q ↔ (L = 1 ∧ (q = 3 ∨ q = 5 ∨ q = 7)) ∨ (L = 2 ∧ q = 3) := by
  constructor
  · intro h
    by_cases big : 3 ≤ L
    · obtain ⟨ss,hall,identity⟩ := h
      have bad := PrimePathAllExponents.all_exponents ss big hq hall
      exact False.elim ((Nat.ne_of_lt bad) identity)
    by_cases first : L = 1
    · subst L
      have hsmall : q < 9 := by
        by_cases nine : 9 ≤ q
        · exact False.elim (x_two_large nine h)
        · omega
      omega
    · have second : L = 2 := by omega
      subst L
      have hsmall : q < 5 := by
        by_cases five : 5 ≤ q
        · exact False.elim (x_four_large five h)
        · omega
      omega
  · rintro (⟨rfl,h⟩ | ⟨rfl,rfl⟩)
    · rcases h with rfl|rfl|rfl
      · exact exhibits.1
      · exact exhibits.2.1
      · exact exhibits.2.2.1
    · exact exhibits.2.2.2

/-- In the even binary prime-power case of W154, L = 2^t q^j with
t positive. The only single-path identity occurs at t=1, j=0, q=3. -/
theorem even_binary_prime_power {t j q : Nat} (ht : 0 < t) (hq : 3 ≤ q)
    (hodd : q % 2 = 1) :
    Realized (2 ^ t * q ^ j) q ↔ t = 1 ∧ j = 0 ∧ q = 3 := by
  have a : 2 ≤ 2 ^ t := Nat.pow_le_pow_right (n := 2) (by decide) ht
  have b : 1 ≤ q ^ j := Nat.pow_pos (by omega) (n := j)
  have low := Nat.mul_le_mul_left (2 ^ t) b
  rw [Nat.mul_one] at low
  constructor
  · intro h
    obtain cases := (classified (by omega : 1 ≤ 2 ^ t * q ^ j) hq hodd).mp h
    obtain ⟨eq,q3⟩ : 2 ^ t * q ^ j = 2 ∧ q = 3 := by
      rcases cases with h1 | h2
      · omega
      · exact h2
    have t1 : t = 1 := by
      by_cases tt : 2 ≤ t
      · have high := Nat.pow_le_pow_right (n := 2) (by decide) tt
        omega
      · omega
    have j0 : j = 0 := by
      by_cases jj : 1 ≤ j
      · have high := Nat.pow_le_pow_right (n := q) (by omega) jj
        rw [Nat.pow_one] at high
        have big := Nat.mul_le_mul_left (2 ^ t) (Nat.le_trans hq high)
        omega
      · omega
    exact ⟨t1,j0,q3⟩
  · intro cases
    obtain ⟨rfl,rfl,rfl⟩ := cases
    exact exhibits.2.2.2

end PrimePathClassification
