import ConcreteAlteredWords
import DyadicPrimeCount
import AlterationDensity
import Mathlib.Tactic.Linarith
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace DenseSidon.MixedRadix

def survivingSet : Set ℕ := alteredCoordinates.word '' {p | alteredCoordinates.survives eligiblePrime p}

theorem survivingSet_sidon : IsSidon survivingSet := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ eq
  exact alteredCoordinates.survivors_sidon _ ha hb hc hd eq

set_option exponentiation.threshold 600 in
private theorem labelled_count (k N : ℕ) (hk : 10000000≤k) (low : stageCutoff k≤N) :
    let L := 408*(k*k)/985
    Nat.primeCounting (2^(L-1)) ≤ (Set.Icc 1 N ∩ survivingSet).ncard + (erased k).length + 2^500 := by
  classical
  let L := 408*(k*k)/985
  let n := 2^(L-1)
  let U := Nat.primesLE n \ Finset.range (2^500)
  let D := (erased k).toFinset
  let S := U \ D
  have sq := Nat.mul_le_mul_right k hk
  have pos : 0<L := by dsimp [L]; omega
  have smaller : n<2^L := Nat.pow_lt_pow_right (by decide) (by omega)
  have info {p : ℕ} (hp : p∈S) : alteredCoordinates.survives eligiblePrime p ∧ alteredHeight p≤k := by
    obtain ⟨hu,hd⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,hcut⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hpr
    have big : 2^500 ≤ p := Nat.le_of_not_gt (fun x => hcut (Finset.mem_range.mpr x))
    have eligible : eligiblePrime p := ⟨prime,big⟩
    have height := alteredHeight_le prime.ne_zero (Nat.lt_of_le_of_lt le smaller)
      (show 985*L≤408*(k*k) by dsimp [L]; omega)
    have good : ¬alteredCoordinates.discard eligiblePrime p := by
      intro bad
      exact hd (List.mem_toFinset.mpr (erased_mem eligible height bad))
    exact ⟨⟨eligible,good⟩,height⟩
  have captured : S.card ≤ (Set.Icc 1 N ∩ survivingSet).ncard := by
    rw [←Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn alteredCoordinates.word
    · intro p hp
      obtain ⟨safe,height⟩ := info hp
      have valid := altered_valid safe.1
      have wpos := alteredCoordinates.word_positive valid (alteredHeight_spec safe.1.1.ne_zero).1
      have wbound := alteredCoordinates.word_below altered_grows altered_upper valid height
      exact ⟨⟨wpos,le_trans (Nat.le_of_lt wbound) low⟩,p,safe,rfl⟩
    · intro p hp r hr eq
      exact altered_inj (info hp).1.1 (info hr).1.1 eq
    · exact (Set.finite_Icc _ _).subset Set.inter_subset_left
  have pcount := (Finset.card_le_card_sdiff_add_card (s:=Nat.primesLE n) (t:=Finset.range (2^500)))
  rw [Nat.primesLE_card_eq_primeCounting,Finset.card_range] at pcount
  change Nat.primeCounting n ≤ U.card+2^500 at pcount
  have deletion : U.card≤S.card+D.card := Finset.card_le_card_sdiff_add_card
  have dcount : D.card≤(erased k).length := List.toFinset_card_le
  exact le_trans pcount (Nat.add_le_add_right (le_trans deletion (Nat.add_le_add captured dcount)) _)

theorem survivingSet_degree_nine {N : ℕ} (bound : stageCutoff 10000000≤N) :
    N^9 ≤ (Set.Icc 1 N ∩ survivingSet).ncard^22 := by
  obtain ⟨k,hk,lo,hi⟩ := stage_window bound
  let L := 408*(k*k)/985
  have sq := Nat.mul_le_mul_right k hk
  have pos : 0<L := by dsimp [L]; omega
  have estimate := DenseSidon.PrimeCount.dyadic (L-1)
  rw [show L-1+1=L by omega] at estimate
  have supply := altered_prime_supply hk L rfl estimate (labelled_count k N hk lo) (erased_size k)
  exact altered_stage_density hk (Nat.le_of_lt hi) supply

theorem survivingSet_infinite : survivingSet.Infinite := by
  intro finite
  let N := max (stageCutoff 10000000) (survivingSet.ncard^22+1)
  have low : stageCutoff 10000000≤N := le_max_left _ _
  have tooLarge : survivingSet.ncard^22+1≤N := le_max_right _ _
  have hN : 0<N := by omega
  have endBound := survivingSet_degree_nine low
  have card := Set.ncard_le_ncard (s:=Set.Icc 1 N ∩ survivingSet) Set.inter_subset_right finite
  have cap := le_trans endBound (Nat.pow_le_pow_left card 22)
  have raised : N≤N^9 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN (by decide : 1≤9)
  omega

/-- The same surviving prime sequence meets all integer Erdős 39 bounds for
parameters 3 through 11, with constant one at every sufficiently large cutoff. -/
theorem erdos39_integer_bounds_through_eleven :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ d : ℕ, 2<d → d≤11 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀≤N →
        N^(d-2) ≤ (Set.Icc 1 N ∩ A).ncard^(2*d) := by
  refine ⟨survivingSet,survivingSet_infinite,survivingSet_sidon,?_⟩
  intro d hd h11
  refine ⟨stageCutoff 10000000,?_⟩
  intro N low
  have pos : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) low
  exact density_through_eleven pos hd h11 (survivingSet_degree_nine low)

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.survivingSet_sidon
#print axioms DenseSidon.MixedRadix.survivingSet_degree_nine
#print axioms DenseSidon.MixedRadix.erdos39_integer_bounds_through_eleven

namespace DenseSidon.MixedRadix

/-- The surviving labels retain their stage count before a fixed rational
exponent is chosen. -/
theorem survivingSet_stage_count {k N : ℕ} (hk : 10000000 ≤ k) (low : stageCutoff k ≤ N) :
    2 ^ (408*(k*k)/985-4*k) ≤ (Set.Icc 1 N ∩ survivingSet).ncard := by
  let L := 408*(k*k)/985
  have sq := Nat.mul_le_mul_right k hk
  have pos : 0 < L := by dsimp [L]; omega
  have estimate := DenseSidon.PrimeCount.dyadic (L-1)
  rw [show L-1+1=L by omega] at estimate
  exact altered_prime_supply hk L rfl estimate (labelled_count k N hk low) (erased_size k)

/-- At height k the loss relative to the exponent 408/985 is explicitly at most
a factor 2^(5980k+2616) in the 985th power of the counting function. -/
theorem survivingSet_endpoint_loss {k N : ℕ} (hk : 10000000 ≤ k)
    (hl : stageCutoff k ≤ N) (hu : N ≤ stageCutoff (k+1)) :
    N^408 ≤ (Set.Icc 1 N ∩ survivingSet).ncard^985 * 2^(5980*k+2616) := by
  let t := 408*(k*k)/985-4*k
  have lost : 408*(k*k) ≤ 985*t+3940*k+984 := by dsimp [t]; omega
  have ex : ((k+1)*(k+1)+3*(k+1))*408 ≤ t*985+(5980*k+2616) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  have cap := Nat.pow_le_pow_left hu 408
  unfold stageCutoff at cap
  rw [←Nat.pow_mul] at cap
  have lo := Nat.pow_le_pow_left (survivingSet_stage_count hk hl) 985
  change (2^t)^985 ≤ _ at lo
  rw [←Nat.pow_mul] at lo
  exact cap.trans ((Nat.pow_le_pow_right (by decide : 0<2) ex).trans (by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ lo))

/-- One fixed infinite Sidon set attains every rational exponent strictly
less than 408/985 at every sufficiently large cutoff, with multiplicative constant one. -/
theorem survivingSet_all_rational_exponents (a b : ℕ) (hab : 985*a < 408*b) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N^a ≤ (Set.Icc 1 N ∩ survivingSet).ncard^b := by
  let s := max 10000000 (8865*a+4924*b+1)
  refine ⟨stageCutoff s, ?_⟩
  intro N hn
  obtain ⟨k,hk,low,high⟩ := stage_window hn
  have big : 10000000 ≤ k := (le_max_left _ _).trans hk
  have room0 : 8865*a+4924*b ≤ k := by
    have h : 8865*a+4924*b+1 ≤ k := (le_max_right _ _).trans hk
    omega
  let t := 408*(k*k)/985-4*k
  have lost : 408*(k*k) ≤ 985*t+3940*k+984 := by dsimp [t]; omega
  have gap := Nat.mul_le_mul_right (k*k) (show 985*a+1 ≤ 408*b by omega)
  have room := Nat.mul_le_mul_right k room0
  have loss := Nat.mul_le_mul_right b lost
  have sa := Nat.mul_le_mul_right a (show 4 ≤ 4*k by omega)
  have sb := Nat.mul_le_mul_right b (show 984 ≤ 984*k by omega)
  have ex : ((k+1)*(k+1)+3*(k+1))*a ≤ t*b := by
    nlinarith only [gap,room,loss,sa,sb]
  have upper := Nat.pow_le_pow_left (Nat.le_of_lt high) a
  unfold stageCutoff at upper
  rw [←Nat.pow_mul] at upper
  have lower := Nat.pow_le_pow_left (survivingSet_stage_count big low) b
  change (2^t)^b ≤ _ at lower
  rw [←Nat.pow_mul] at lower
  exact upper.trans ((Nat.pow_le_pow_right (by decide : 0<2) ex).trans lower)

end DenseSidon.MixedRadix

#print axioms DenseSidon.MixedRadix.survivingSet_stage_count
#print axioms DenseSidon.MixedRadix.survivingSet_endpoint_loss
#print axioms DenseSidon.MixedRadix.survivingSet_all_rational_exponents

namespace DenseSidon.MixedRadix

set_option exponentiation.threshold 600 in
/-- After the exceptional prime labels are discarded, the counting function
keeps the prime supply up to its original logarithmic denominator. -/
theorem survivingSet_logarithmic_stage_count {k N : ℕ} (hk : 10000000 ≤ k)
    (low : stageCutoff k ≤ N) :
    let L := 408*(k*k)/985
    2^(L-2) ≤ L * (Set.Icc 1 N ∩ survivingSet).ncard := by
  let L := 408*(k*k)/985
  let D := (erased k).length
  let M := (Set.Icc 1 N ∩ survivingSet).ncard
  let t := L-4*k-2
  have sq := Nat.mul_le_mul_right k hk
  have large : 500 ≤ t := by dsimp [t,L]; omega
  have two : 2≤L := by dsimp [L]; omega
  have estimate := DenseSidon.PrimeCount.dyadic (L-1)
  rw [show L-1+1=L by omega] at estimate
  have total := labelled_count k N hk low
  change Nat.primeCounting (2^(L-1)) ≤ M+D+2^500 at total
  have small : D ≤ 2^t := (erased_size k).trans (total_deletion_room k hk)
  have cutoff : 2^500 ≤ (2:ℕ)^t := Nat.pow_le_pow_right (by decide) large
  have powpos : 0<(2:ℕ)^t := Nat.pow_pos (by decide)
  have kb : k ≤ (2:ℕ)^k := Nat.le_of_lt Nat.lt_two_pow_self
  have kk := Nat.mul_le_mul kb kb
  rw [←Nat.pow_add] at kk
  have lb : L ≤ (2:ℕ)^(k+k) := by dsimp [L]; omega
  have base := Nat.mul_le_mul lb (show D+2^500+1 ≤ 4*2^t by omega)
  have id : (2:ℕ)^(k+k)*(4*2^t) = 2^(k+k+2+t) := by
    rw [Nat.pow_add 2 (k+k+2) t, Nat.pow_add 2 (k+k) 2, Nat.mul_assoc]
  have spill : L*(D+2^500+1) ≤ 2^(L-2) := by
    rw [id] at base
    exact base.trans (Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega))
  have cap := Nat.mul_le_mul (show L-1 ≤ L by omega) total
  have algebra : L*(M+D+2^500)+L = L*M+L*(D+2^500+1) := by simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  have enough := estimate.trans (Nat.add_le_add_right cap L)
  rw [algebra] at enough
  have double : (2:ℕ)^(L-1) = 2^(L-2)*2 := by
    rw [show L-1 = (L-2)+1 by omega, Nat.pow_succ]
  rw [double] at enough
  change 2^(L-2) ≤ L*M
  omega

/-- With the logarithmic factor displayed, the linear exponent loss at the next
height is 2040k+4586. -/
theorem survivingSet_logarithmic_endpoint {k N : ℕ} (hk : 10000000 ≤ k)
    (lo : stageCutoff k ≤ N) (hi : N ≤ stageCutoff (k+1)) :
    let L := 408*(k*k)/985
    N^408 ≤ (L*(Set.Icc 1 N ∩ survivingSet).ncard)^985 * 2^(2040*k+4586) := by
  let L := 408*(k*k)/985
  have sq := Nat.mul_le_mul_right k hk
  have lost : 408*(k*k) ≤ 985*(L-2)+2954 := by dsimp [L]; omega
  have ex : ((k+1)*(k+1)+3*(k+1))*408 ≤ (L-2)*985 + (2040*k+4586) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have cap := Nat.pow_le_pow_left hi 408
  unfold stageCutoff at cap
  rw [←Nat.pow_mul] at cap
  have lower := Nat.pow_le_pow_left (survivingSet_logarithmic_stage_count hk lo) 985
  change ((2:ℕ)^(L-2))^985 ≤ _ at lower
  rw [←Nat.pow_mul] at lower
  exact cap.trans ((Nat.pow_le_pow_right (by decide : 0<2) ex).trans (by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ lower))

/-- At the stage boundary itself the linear loss is 1224k+2954. -/
theorem survivingSet_logarithmic_boundary {k : ℕ} (hk : 10000000 ≤ k) :
    let L := 408*(k*k)/985
    (stageCutoff k)^408 ≤
      (L*(Set.Icc 1 (stageCutoff k) ∩ survivingSet).ncard)^985 * 2^(1224*k+2954) := by
  let L := 408*(k*k)/985
  have sq := Nat.mul_le_mul_right k hk
  have lost : 408*(k*k) ≤ 985*(L-2)+2954 := by dsimp [L]; omega
  have ex : (k*k+3*k)*408 ≤ (L-2)*985+(1224*k+2954) := by omega
  have lower := Nat.pow_le_pow_left
    (survivingSet_logarithmic_stage_count (N:=stageCutoff k) hk le_rfl) 985
  change ((2:ℕ)^(L-2))^985 ≤ _ at lower
  rw [←Nat.pow_mul] at lower
  unfold stageCutoff
  rw [←Nat.pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0<2) ex).trans (by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ lower)

end DenseSidon.MixedRadix

#print axioms DenseSidon.MixedRadix.survivingSet_logarithmic_stage_count
#print axioms DenseSidon.MixedRadix.survivingSet_logarithmic_endpoint
#print axioms DenseSidon.MixedRadix.survivingSet_logarithmic_boundary

namespace DenseSidon.MixedRadix

/-- The mixed-radix construction of Cilleruelo, specialized to label exponent
408/985. A single Sidon set gives the lower bounds for all admissible powers. -/
theorem pell_sidon_density : ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
    ∀ a b : ℕ, 985*a < 408*b → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      N^a ≤ (Set.Icc 1 N ∩ A).ncard^b :=
  ⟨survivingSet, survivingSet_infinite, survivingSet_sidon,
    survivingSet_all_rational_exponents⟩

end DenseSidon.MixedRadix

#print axioms DenseSidon.MixedRadix.pell_sidon_density
