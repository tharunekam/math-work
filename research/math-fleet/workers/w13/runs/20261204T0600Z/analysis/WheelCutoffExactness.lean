module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# One exact interface between wheel cofactors and common-cutoff mass

The two previously checked namespace bodies below are copied unchanged,
except that their diagnostic print commands are omitted. This standalone
source avoids requiring separately serialized local modules. The new proof
at the end removes the central-square correction on the entire growing
wheel prefix. No uniform mass bound or root proof is asserted.

CommonCutoffMass.lean source SHA256:
bba2f399941870e3baf610365a1458f4fc1c0157614ea20988b93a00c5f5acff
PrimeCofactorStructure.lean source SHA256:
054a38bc1bee71fcd9cd098e8a7b795c2d61d2ac449af111236aa89a4dfe12c8
-/

@[expose] public section

namespace Erdos647CommonCutoff

open Finset

/-- Actual divisors at most the fixed cutoff. -/
def cutoffDivisors (m B : ℕ) : Finset ℕ :=
  m.divisors.filter fun d => d ≤ B

/-- Two integer factors above B in this thin strip must both equal B+1. -/
theorem central_factors_eq {B a b : ℕ}
    (ha : B < a) (hb : B < b)
    (hab : a * b < (B + 1) * (B + 2)) :
    a = B + 1 ∧ b = B + 1 := by
  have ha1 : B + 1 ≤ a := by omega
  have hb1 : B + 1 ≤ b := by omega
  constructor
  · by_contra h
    have ha2 : B + 2 ≤ a := by omega
    have hmul := Nat.mul_le_mul ha2 hb1
    nlinarith
  · by_contra h
    have hb2 : B + 2 ≤ b := by omega
    have hmul := Nat.mul_le_mul ha1 hb2
    omega

/-- In the thin strip, the only divisor not paired from the cutoff side is
the single central divisor B+1 of the square (B+1)^2. -/
theorem divisors_card_eq_twice_cutoff_add_square {m B : ℕ}
    (hlow : B * B < m) (hhigh : m < (B + 1) * (B + 2)) :
    m.divisors.card = 2 * (cutoffDivisors m B).card +
      if m = (B + 1) * (B + 1) then 1 else 0 := by
  have hm : m ≠ 0 := by omega
  let S := cutoffDivisors m B
  let E := S.image fun d => m / d
  let P := S ∪ E
  have hS (d : ℕ) (hd : d ∈ S) : d ∣ m ∧ d ≤ B := by
    obtain ⟨hdiv, hbound⟩ := mem_filter.mp hd
    exact ⟨(Nat.mem_divisors.mp hdiv).1, hbound⟩
  have hdisjoint : Disjoint S E := by
    rw [disjoint_left]
    intro x hx hE
    obtain ⟨y, hy, hyeq⟩ := mem_image.mp hE
    have hproduct := Nat.mul_div_cancel' (hS y hy).1
    rw [hyeq] at hproduct
    have hbound := Nat.mul_le_mul (hS y hy).2 (hS x hx).2
    omega
  have hinj : Set.InjOn (fun d => m / d) S := by
    intro x hx y hy hxy
    have h := congrArg (fun z => m / z) hxy
    rw [Nat.div_div_self (hS x hx).1 hm,
      Nat.div_div_self (hS y hy).1 hm] at h
    exact h
  have hEcard : E.card = S.card := card_image_of_injOn hinj
  have hPcard : P.card = 2 * S.card := by
    dsimp [P]
    rw [card_union_of_disjoint hdisjoint, hEcard]
    omega
  have hPsubset : P ⊆ m.divisors := by
    intro d hd
    rcases mem_union.mp hd with hd | hd
    · exact (mem_filter.mp hd).1
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hS x hx).1, hm⟩
  have hexhaust (d : ℕ) (hd : d ∈ m.divisors) :
      d ∈ P ∨ (m = (B + 1) * (B + 1) ∧ d = B + 1) := by
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    by_cases hsmall : d ≤ B
    · exact Or.inl (mem_union_left _ (mem_filter.mpr ⟨hd, hsmall⟩))
    by_cases hcomplement : m / d ≤ B
    · apply Or.inl
      apply mem_union_right
      apply mem_image.mpr
      refine ⟨m / d, ?_, Nat.div_div_self hdm hm⟩
      exact mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdm, hm⟩, hcomplement⟩
    have hproduct : d * (m / d) = m := Nat.mul_div_cancel' hdm
    have hcentral := central_factors_eq (by omega : B < d)
      (by omega : B < m / d) (by simpa only [hproduct] using hhigh)
    have hcentral_product : d * (m / d) = (B + 1) * (B + 1) :=
      congrArg₂ (fun x y : ℕ => x * y) hcentral.1 hcentral.2
    exact Or.inr ⟨hproduct.symm.trans hcentral_product, hcentral.1⟩
  by_cases hsquare : m = (B + 1) * (B + 1)
  · have hcenter : B + 1 ∈ m.divisors := by
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hm⟩
      rw [hsquare]
      exact dvd_mul_right _ _
    have hcenter_not : B + 1 ∉ P := by
      intro h
      rcases mem_union.mp h with h | h
      · have := (hS (B + 1) h).2
        omega
      · obtain ⟨d, hd, heq⟩ := mem_image.mp h
        have hproduct := Nat.mul_div_cancel' (hS d hd).1
        rw [heq, hsquare] at hproduct
        have hbound := (hS d hd).2
        nlinarith
    have heq : m.divisors = insert (B + 1) P := by
      ext d
      constructor
      · intro hd
        rcases hexhaust d hd with h | h
        · exact mem_insert_of_mem h
        · exact mem_insert.mpr (Or.inl h.2)
      · intro hd
        rcases mem_insert.mp hd with rfl | hd
        · exact hcenter
        · exact hPsubset hd
    rw [heq, card_insert_of_notMem hcenter_not, hPcard, if_pos hsquare]
  · have heq : m.divisors = P := by
      apply Subset.antisymm
      · intro d hd
        rcases hexhaust d hd with h | h
        · exact h
        · exact (hsquare h.1).elim
      · exact hPsubset
    rw [heq, hPcard, if_neg hsquare, Nat.add_zero]

/-- The actual divisor mass in the K predecessors. -/
def prefixMass (n K : ℕ) : ℕ :=
  ∑ i ∈ range K, (n - (i + 1)).divisors.card

/-- The mass counted using only divisors at most the common cutoff B. -/
def cutoffMass (n K B : ℕ) : ℕ :=
  ∑ i ∈ range K, (cutoffDivisors (n - (i + 1)) B).card

/-- Shifts at which the one possible central square occurs. -/
def squareShifts (n K B : ℕ) : Finset ℕ :=
  (range K).filter fun i => n - (i + 1) = (B + 1) * (B + 1)

/-- Exact common-cutoff comparison, retaining the possible square correction. -/
theorem prefix_mass_eq_twice_cutoff_add_square_shifts {n K B : ℕ}
    (hlow : B * B < n - K) (hhigh : n - K ≤ (B + 1) * (B + 1))
    (hKB : K ≤ B) :
    prefixMass n K = 2 * cutoffMass n K B + (squareShifts n K B).card := by
  have hKn : K < n := by omega
  have hterm (i : ℕ) (hi : i ∈ range K) :
      (n - (i + 1)).divisors.card =
        2 * (cutoffDivisors (n - (i + 1)) B).card +
          if n - (i + 1) = (B + 1) * (B + 1) then 1 else 0 := by
    have hiK := mem_range.mp hi
    apply divisors_card_eq_twice_cutoff_add_square (by omega)
    have hlt : n - (i + 1) < n := by omega
    have hn : n ≤ (B + 1) * (B + 1) + K := by omega
    nlinarith
  unfold prefixMass cutoffMass squareShifts
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum]
  simp

/-- The central square occurs at at most one shift of a positive window. -/
theorem square_shifts_card_le_one {n K B : ℕ} (hKn : K < n) :
    (squareShifts n K B).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiK, hieq⟩ := mem_filter.mp hi
  obtain ⟨hjK, hjeq⟩ := mem_filter.mp hj
  have hiKn := mem_range.mp hiK
  have hjKn := mem_range.mp hjK
  omega

/-- Under the upper endpoint condition the central square occurs exactly
when it is strictly below n. Equality at the lower endpoint is included. -/
theorem square_shifts_card_eq_indicator {n K B : ℕ}
    (hKn : K < n) (hhigh : n - K ≤ (B + 1) * (B + 1)) :
    (squareShifts n K B).card =
      if (B + 1) * (B + 1) < n then 1 else 0 := by
  by_cases hsquare : (B + 1) * (B + 1) < n
  · let j := n - (B + 1) * (B + 1) - 1
    have hj : j < K := by dsimp [j]; omega
    have hjeq : n - (j + 1) = (B + 1) * (B + 1) := by dsimp [j]; omega
    have hset : squareShifts n K B = {j} := by
      ext i
      simp only [squareShifts, mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hi, heq⟩
        dsimp [j]
        omega
      · intro heq
        subst i
        exact ⟨hj, hjeq⟩
    rw [hset, card_singleton, if_pos hsquare]
  · have hempty : squareShifts n K B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiK, heq⟩ := mem_filter.mp hi
      have hiKn := mem_range.mp hiK
      omega
    rw [hempty, card_empty, if_neg hsquare]

/-- Exact scalar correction to the doubled common-cutoff mass. -/
theorem prefix_mass_eq_twice_cutoff_add_indicator {n K B : ℕ}
    (hlow : B * B < n - K) (hhigh : n - K ≤ (B + 1) * (B + 1))
    (hKB : K ≤ B) :
    prefixMass n K = 2 * cutoffMass n K B +
      if (B + 1) * (B + 1) < n then 1 else 0 := by
  rw [prefix_mass_eq_twice_cutoff_add_square_shifts hlow hhigh hKB,
    square_shifts_card_eq_indicator (by omega : K < n) hhigh]

/-- The common-cutoff pairing loses at most one divisor over the entire window. -/
theorem prefix_mass_cutoff_error_le_one {n K B : ℕ}
    (hlow : B * B < n - K) (hhigh : n - K ≤ (B + 1) * (B + 1))
    (hKB : K ≤ B) :
    2 * cutoffMass n K B ≤ prefixMass n K ∧
      prefixMass n K ≤ 2 * cutoffMass n K B + 1 := by
  have heq := prefix_mass_eq_twice_cutoff_add_square_shifts hlow hhigh hKB
  have hcard := square_shifts_card_le_one (B := B) (by omega : K < n)
  omega

end Erdos647CommonCutoff

namespace Erdos647PrimeCofactors

/- The wheel definition and three elementary lemmas below are copied unchanged
from AdaptiveDivisorBoundary.lean, SHA256
5a16774ecf7256ca8556a874ea756252be5d77e912332b7d0dbf884821f33a63.
Only the namespace is different. -/

/-- A recursively constructed common multiple: one primorial at each
successive halving of the index. -/
def primorialWheel (b : ℕ) : ℕ :=
  if _hb : b = 0 then 1 else primorial b * primorialWheel (b / 2)
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hb) (by decide)

theorem primorialWheel_pos (b : ℕ) : 0 < primorialWheel b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rw [primorialWheel]
    split_ifs with hb
    · omega
    · exact Nat.mul_pos (primorial_pos b)
        (ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)))

/-- Every positive integer through `b` divides the constructed endpoint.
Remove one prime factor; the residual quotient is at most `b / 2`. -/
theorem dvd_primorialWheel (b : ℕ) :
    ∀ d : ℕ, 0 < d → d ≤ b → d ∣ primorialWheel b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro d hd hdb
    have hb : 0 < b := hd.trans_le hdb
    by_cases hd1 : d = 1
    · simp [hd1]
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hpd : d.minFac ≤ d := Nat.minFac_le hd
    have hq : d / d.minFac ≤ b / 2 :=
      (Nat.div_le_div_left hp.two_le (by decide)).trans (Nat.div_le_div_right hdb)
    have hqdiv := ih (b / 2) (Nat.div_lt_self hb (by decide))
      (d / d.minFac) (Nat.div_pos hpd hp.pos) hq
    have hpdiv : d.minFac ∣ primorial b :=
      hp.dvd_primorial_iff.mpr (hpd.trans hdb)
    rw [primorialWheel, dif_neg (Nat.ne_of_gt hb)]
    simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd d)] using
      Nat.mul_dvd_mul hpdiv hqdiv

/-- The positive index itself divides the endpoint, so endpoints grow
without requiring a strict monotonicity statement. -/
theorem le_primorialWheel {b : ℕ} (hb : 0 < b) : b ≤ primorialWheel b :=
  Nat.le_of_dvd (primorialWheel_pos b) (dvd_primorialWheel b b hb le_rfl)

/-- The cofactor after removing the exact shift divisor. -/
def cofactor (n k : ℕ) : ℕ := n / k - 1

theorem sub_eq_mul_cofactor {n k : ℕ} (hkn : k ∣ n) :
    n - k = k * cofactor n k := by
  rw [cofactor, Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hkn, Nat.mul_one]

/-- A whole primorial survives in the quotient, so no prime up to `B`
can divide its predecessor. Positivity prevents truncated subtraction at zero. -/
theorem prime_not_dvd_cofactor
    {n B k p : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hdiv : k * primorial B ∣ n) (hp : p.Prime) (hpB : p ≤ B) :
    ¬p ∣ cofactor n k := by
  have hkdiv : k ∣ n := (Nat.dvd_mul_right k (primorial B)).trans hdiv
  have hqpos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hkdiv) hk
  have hPdiv : primorial B ∣ n / k := Nat.dvd_div_of_mul_dvd hdiv
  have hpdiv : p ∣ n / k := (hp.dvd_primorial_iff.mpr hpB).trans hPdiv
  have hcop : (n / k).Coprime (n / k - 1) :=
    (Nat.coprime_self_sub_right hqpos).mpr (by simp)
  exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpdiv hcop)

/-- The removed shift has only primes up to `B`; its cofactor has none. -/
theorem shift_coprime_cofactor
    {n B k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkB : k ≤ B)
    (hdiv : k * primorial B ∣ n) : k.Coprime (cofactor n k) := by
  apply Nat.coprime_of_dvd
  intro p hp hpk
  exact prime_not_dvd_cofactor hn hk hdiv hp ((Nat.le_of_dvd hk hpk).trans hkB)

/-- A common prime of two cofactors would divide the nonzero shift
difference, contradicting the absence of all primes through `B`. -/
theorem cofactors_coprime_of_lt
    {n B k l : ℕ} (hn : 0 < n) (hk : 0 < k) (hkl : k < l) (hlB : l ≤ B)
    (hkdiv : k * primorial B ∣ n) (hldiv : l * primorial B ∣ n) :
    (cofactor n k).Coprime (cofactor n l) := by
  have hkdvd : k ∣ n := (Nat.dvd_mul_right k (primorial B)).trans hkdiv
  have hldvd : l ∣ n := (Nat.dvd_mul_right l (primorial B)).trans hldiv
  have hln : l ≤ n := Nat.le_of_dvd hn hldvd
  apply Nat.coprime_of_dvd
  intro p hp hpk hpl
  have hpk' : p ∣ n - k := by
    rw [sub_eq_mul_cofactor hkdvd]
    exact Nat.dvd_mul_left_of_dvd hpk k
  have hpl' : p ∣ n - l := by
    rw [sub_eq_mul_cofactor hldvd]
    exact Nat.dvd_mul_left_of_dvd hpl l
  have hdiff : p ∣ l - k := by
    have h := Nat.dvd_sub hpk' hpl'
    have he : n - k - (n - l) = l - k := by omega
    rwa [he] at h
  have hpB : p ≤ B :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hkl) hdiff).trans ((Nat.sub_le l k).trans hlB)
  exact prime_not_dvd_cofactor hn hk hkdiv hp hpB hpk

theorem cofactors_coprime
    {n B k l : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hkB : k ≤ B) (hl : 0 < l) (hlB : l ≤ B) (hne : k ≠ l)
    (hkdiv : k * primorial B ∣ n) (hldiv : l * primorial B ∣ n) :
    (cofactor n k).Coprime (cofactor n l) := by
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · exact cofactors_coprime_of_lt hn hk hkl hlB hkdiv hldiv
  · exact (cofactors_coprime_of_lt hn hl hlk hkB hldiv hkdiv).symm

/-- The divisor count factors exactly under the displayed arithmetic
structure; no primality of the cofactor is assumed. -/
theorem sigma_shift_eq_mul
    {n B k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkB : k ≤ B)
    (hdiv : k * primorial B ∣ n) :
    ArithmeticFunction.sigma 0 (n - k) =
      ArithmeticFunction.sigma 0 k * ArithmeticFunction.sigma 0 (cofactor n k) := by
  have hkdiv : k ∣ n := (Nat.dvd_mul_right k (primorial B)).trans hdiv
  rw [sub_eq_mul_cofactor hkdiv]
  simpa only [ArithmeticFunction.sigma_zero_apply] using
    (shift_coprime_cofactor hn hk hkB hdiv).card_divisors_mul

/-- At every shift through `b/2`, a complete primorial remains after
division by that shift in every positive multiplier of the wheel. -/
theorem shift_mul_primorial_dvd_wheel
    {b k : ℕ} (t : ℕ) (hk : 0 < k) (hkb : k ≤ b / 2) :
    k * primorial b ∣ primorialWheel b * t := by
  have hb : b ≠ 0 := by omega
  have hhalf := dvd_primorialWheel (b / 2) k hk hkb
  have hmul : k * primorial b ∣ primorial b * primorialWheel (b / 2) := by
    simpa only [Nat.mul_comm k (primorial b)] using Nat.mul_dvd_mul_left (primorial b) hhalf
  rw [primorialWheel, dif_neg hb]
  exact Nat.dvd_mul_right_of_dvd hmul t

/-- Every cofactor in the growing prefix avoids every prime through `b`.
The multiplier is only assumed positive, with no prime-tuple hypotheses. -/
theorem wheel_cofactor_rough
    {b t k p : ℕ} (ht : 0 < t) (hk : 0 < k) (hkb : k ≤ b / 2)
    (hp : p.Prime) (hpb : p ≤ b) :
    ¬p ∣ cofactor (primorialWheel b * t) k :=
  prime_not_dvd_cofactor (Nat.mul_pos (primorialWheel_pos b) ht) hk
    (shift_mul_primorial_dvd_wheel t hk hkb) hp hpb

/-- Distinct cofactors in the whole growing prefix are pairwise coprime.
This is an unconditional interaction between different variable shifts. -/
theorem wheel_cofactors_pairwise_coprime
    {b t k l : ℕ} (ht : 0 < t)
    (hk : 0 < k) (hkb : k ≤ b / 2) (hl : 0 < l) (hlb : l ≤ b / 2) (hne : k ≠ l) :
    (cofactor (primorialWheel b * t) k).Coprime (cofactor (primorialWheel b * t) l) := by
  exact cofactors_coprime (Nat.mul_pos (primorialWheel_pos b) ht)
    hk (hkb.trans (Nat.div_le_self b 2)) hl (hlb.trans (Nat.div_le_self b 2)) hne
    (shift_mul_primorial_dvd_wheel t hk hkb) (shift_mul_primorial_dvd_wheel t hl hlb)

/-- The exact divisor-count budget can be expressed through the cofactor
at every shift in the growing prefix. This establishes an equivalence of
the budgets, without claiming that either side holds. -/
theorem wheel_budget_iff
    {b t k : ℕ} (ht : 0 < t) (hk : 0 < k) (hkb : k ≤ b / 2) :
    ArithmeticFunction.sigma 0 (primorialWheel b * t - k) ≤ k + 2 ↔
      ArithmeticFunction.sigma 0 k *
        ArithmeticFunction.sigma 0 (cofactor (primorialWheel b * t) k) ≤ k + 2 := by
  rw [sigma_shift_eq_mul (Nat.mul_pos (primorialWheel_pos b) ht) hk
    (hkb.trans (Nat.div_le_self b 2)) (shift_mul_primorial_dvd_wheel t hk hkb)]

end Erdos647PrimeCofactors


namespace Erdos647WheelCutoff

open Erdos647PrimeCofactors Erdos647CommonCutoff

/-- A cofactor whose quotient retains the prime 3 is 2 modulo 3 and cannot
be square. Positivity prevents truncation when subtracting one. -/
theorem cofactor_not_square
    {n b k : ℕ} (hn : 0 < n) (hb : 3 ≤ b) (hk : 0 < k)
    (hdiv : k * primorial b ∣ n) : ¬IsSquare (cofactor n k) := by
  have hkdiv : k ∣ n := (Nat.dvd_mul_right k (primorial b)).trans hdiv
  have hquotpos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hkdiv) hk
  have hprimorial : primorial b ∣ n / k := Nat.dvd_div_of_mul_dvd hdiv
  have hthree : 3 ∣ n / k :=
    (Nat.prime_three.dvd_primorial_iff.mpr hb).trans hprimorial
  have hquotmod : n / k % 3 = 0 := Nat.mod_eq_zero_of_dvd hthree
  have hmod : cofactor n k % 3 = 2 := by dsimp [cofactor]; omega
  rintro ⟨a, ha⟩
  rw [ha, Nat.mul_mod] at hmod
  have hlt := Nat.mod_lt a (by decide : 0 < 3)
  have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hcases with h | h | h <;> simp [h] at hmod

/-- Coprimality transfers nonsquareness of the cofactor to the predecessor. -/
theorem predecessor_not_square
    {n b k : ℕ} (hn : 0 < n) (hb : 3 ≤ b) (hk : 0 < k) (hkb : k ≤ b)
    (hdiv : k * primorial b ∣ n) : ¬IsSquare (n - k) := by
  have hkdiv : k ∣ n := (Nat.dvd_mul_right k (primorial b)).trans hdiv
  have hcop := shift_coprime_cofactor hn hk hkb hdiv
  have hunit : IsUnit (gcd (cofactor n k) k) := by
    rw [gcd_eq_nat_gcd, hcop.symm.gcd_eq_one]
    exact isUnit_one
  rintro ⟨a, ha⟩
  have hproduct : cofactor n k * k = a ^ 2 := by
    rw [Nat.mul_comm, ← sub_eq_mul_cofactor hkdiv]
    simpa only [pow_two] using ha
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow hunit hproduct
  exact cofactor_not_square hn hb hk hdiv ⟨x, by simpa only [pow_two] using hx⟩

/-- On the whole growing wheel prefix the complete common-cutoff pairing
accounts for exactly half the divisor mass, with no square correction. -/
theorem wheel_prefix_cutoff_exact
    {b t K B : ℕ} (hb : 3 ≤ b) (ht : 0 < t) (hK : K ≤ b / 2)
    (hlow : B * B < primorialWheel b * t - K)
    (hhigh : primorialWheel b * t - K ≤ (B + 1) * (B + 1))
    (hKB : K ≤ B) :
    prefixMass (primorialWheel b * t) K =
      2 * cutoffMass (primorialWheel b * t) K B := by
  have heq := prefix_mass_eq_twice_cutoff_add_square_shifts hlow hhigh hKB
  have hempty : squareShifts (primorialWheel b * t) K B = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hiK, hieq⟩ := Finset.mem_filter.mp hi
    have hiKn := Finset.mem_range.mp hiK
    have hki : 0 < i + 1 := by omega
    have hhalf : i + 1 ≤ b / 2 := by omega
    have hdiv := shift_mul_primorial_dvd_wheel t hki hhalf
    exact predecessor_not_square (Nat.mul_pos (primorialWheel_pos b) ht) hb hki
      (hhalf.trans (Nat.div_le_self b 2)) hdiv ⟨B + 1, hieq⟩
  rw [hempty, Finset.card_empty, Nat.add_zero] at heq
  exact heq

end Erdos647WheelCutoff

#print axioms Erdos647WheelCutoff.cofactor_not_square
#print axioms Erdos647WheelCutoff.predecessor_not_square
#print axioms Erdos647WheelCutoff.wheel_prefix_cutoff_exact
