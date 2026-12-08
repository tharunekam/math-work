import ConcreteAlteredWords
import DyadicPrimeCount
import AlterationDensity
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace DenseSidon.MixedRadix

def survivingSet : Set ℕ := alteredCoordinates.word '' {p | alteredCoordinates.survives eligiblePrime p}

theorem survivingSet_sidon : IsSidon survivingSet := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ eq
  exact alteredCoordinates.survivors_sidon _ ha hb hc hd eq

set_option exponentiation.threshold 600 in
private theorem labelled_count (k N : ℕ) (hk : 4000≤k) (low : stageCutoff k≤N) :
    let L := 7*(k*k)/17
    Nat.primeCounting (2^(L-1)) ≤ (Set.Icc 1 N ∩ survivingSet).ncard + (erased k).length + 2^500 := by
  classical
  let L := 7*(k*k)/17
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
      (show 17*L≤7*(k*k) by dsimp [L]; omega)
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

theorem survivingSet_degree_nine {N : ℕ} (bound : stageCutoff 4000≤N) :
    N^9 ≤ (Set.Icc 1 N ∩ survivingSet).ncard^22 := by
  obtain ⟨k,hk,lo,hi⟩ := stage_window bound
  let L := 7*(k*k)/17
  have sq := Nat.mul_le_mul_right k hk
  have pos : 0<L := by dsimp [L]; omega
  have estimate := DenseSidon.PrimeCount.dyadic (L-1)
  rw [show L-1+1=L by omega] at estimate
  have supply := altered_prime_supply hk L rfl estimate (labelled_count k N hk lo) (erased_size k)
  exact altered_stage_density hk (Nat.le_of_lt hi) supply

theorem survivingSet_infinite : survivingSet.Infinite := by
  intro finite
  let N := max (stageCutoff 4000) (survivingSet.ncard^22+1)
  have low : stageCutoff 4000≤N := le_max_left _ _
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
  refine ⟨stageCutoff 4000,?_⟩
  intro N low
  have pos : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) low
  exact density_through_eleven pos hd h11 (survivingSet_degree_nine low)

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.survivingSet_sidon
#print axioms DenseSidon.MixedRadix.survivingSet_degree_nine
#print axioms DenseSidon.MixedRadix.erdos39_integer_bounds_through_eleven
