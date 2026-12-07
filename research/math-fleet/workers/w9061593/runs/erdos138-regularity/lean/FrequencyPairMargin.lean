import DenseCommonFrequencySlice
import RegisteredFrequencyMargin

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

/-- In the same retained tensor domain, two distinct lower derivative
tuples have a common fiber of positive density. The same progression
therefore tests both rows on the same actual set of shifts. -/
theorem common_frequency_pair {p n : ℕ} [Fact p.Prime]
    (e : Equiv.Perm (Fin (n+1))) (A : Finset (Fin (n+1) → ZMod p))
    {β : ℝ} (βpos : 0 < β) (size : β*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ≤ A.card)
    (margin : 4 ≤ β^2*(Fintype.card (Fin n → ZMod p):ℝ)) :
    ∃ u v : Fin n → ZMod p, u≠v ∧
      ∃ C : Finset (ZMod p), C.Nonempty ∧ β^2/2 ≤ density C ∧
        C ⊆ frequencyFiber (frequencyCoordinate e) A u ∧ C ⊆ frequencyFiber (frequencyCoordinate e) A v := by
  classical
  let E := frequencyCoordinate (p:=p) e
  let row (a : Fin n → ZMod p) := frequencyFiber E A a
  let m : ℝ := Fintype.card (Fin n → ZMod p)
  have mp : 0 < m := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin n → ZMod p))
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have card : (Fintype.card (Fin (n+1) → ZMod p):ℝ) = m*(p:ℝ) := by
    rw [← Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul,ZMod.card]
  have den (S : Finset (ZMod p)) :
      (𝔼 x : ZMod p, if x ∈ S then (1:ℝ) else 0)=(S.card:ℝ)/(p:ℝ) := by
    simp [Fintype.expect_eq_sum_div_card,Finset.sum_boole,ZMod.card]
  have sum : (∑ a, ((row a).card:ℝ))=(A.card:ℝ) := by exact_mod_cast sum_frequency_fiber_sizes E A
  have avg : β ≤ 𝔼 a : Fin n → ZMod p, 𝔼 x : ZMod p, if x∈row a then (1:ℝ) else 0 := by
    simp only [den,Fintype.expect_eq_sum_div_card,← sum_div,sum]
    change β ≤ (A.card:ℝ)/(p:ℝ)/m
    apply (le_div_iff₀ mp).mpr
    apply (le_div_iff₀ pp).mpr
    rw [card] at size
    linarith only [size]
  obtain ⟨u,v,fresh,overlap⟩ := two_distinct_sections_overlap row βpos.le avg margin
  let C := row u ∩ row v
  have dens : β^2/2 ≤ density C := by
    rw [density_eq_card,ZMod.card]
    exact (den C) ▸ overlap
  have pos : 0 < (C.card:ℝ) := by
    rw [density_eq_card,ZMod.card] at dens
    exact lt_of_lt_of_le (mul_pos (by positivity : 0 < β^2/2) pp) ((le_div_iff₀ pp).mp dens)
  exact ⟨u,v,fresh,C,card_pos.mp (by exact_mod_cast pos),dens,inter_subset_left,inter_subset_right⟩

/-- The registered threshold pays the square loss as well as the discarded
diagonal when two sections are required to be distinct. -/
theorem freiman_two_sections_integer_reserve (k m : ℕ) (hm : m ≤ k) :
    2+2*freimanDensityExponent (2^(2*k+8)) m ≤ 2^(3*2^(k+7)) := by
  have exponent := freiman_exponent_bound k m hm
  have pos : 1 ≤ 2^(13*k+22) := Nat.one_le_pow _ 2 (by decide)
  have lift : 2+2*freimanDensityExponent (2^(2*k+8)) m ≤ 2^(13*k+24) := by
    rw [show 13*k+24=(13*k+22)+2 by omega,Nat.pow_add]
    omega
  apply lift.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.pow_add]
  have kcap : k+1 ≤ 2^k := Nat.lt_two_pow_self
  omega

theorem freiman_two_sections_margin (k m p : ℕ) (hm : m ≤ k)
    (large : 2^(2^(3*2^(k+7))) ≤ p) :
    4 ≤ (trimmedMass ((derivativeDelta k)^8/2) ((derivativeDelta k)^8*(derivativeDelta k/2)^10000) m)^2 * (p:ℝ) := by
  let B := 2^(2*k+8)
  let b := freimanDensityExponent B m
  let β := trimmedMass ((derivativeDelta k)^8/2) ((derivativeDelta k)^8*(derivativeDelta k/2)^10000) m
  have λpos : 0 < frequencyReciprocal b := by dsimp [frequencyReciprocal]; positivity
  have low : frequencyReciprocal b ≤ β := trimmed_frequency_binary_floor B m
  have N : 2^(2+2*b) ≤ p := (Nat.pow_le_pow_right (by decide : 0<2)
    (freiman_two_sections_integer_reserve k m hm)).trans large
  have N' : (2:ℝ)^(2+2*b) ≤ p := by exact_mod_cast N
  have q := mul_le_mul_of_nonneg_left N' (sq_nonneg (frequencyReciprocal b))
  have cancel : (frequencyReciprocal b)^2*(2:ℝ)^(2+2*b)=4 := by
    dsimp [frequencyReciprocal]
    rw [pow_add,show 2*b=b*2 by omega,pow_mul,← inv_pow]
    have nz : (2:ℝ)^b ≠ 0 := by positivity
    field_simp
    ring
  rw [cancel] at q
  exact q.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ λpos.le low 2) (Nat.cast_nonneg _))

end E138Regularity.Higher
