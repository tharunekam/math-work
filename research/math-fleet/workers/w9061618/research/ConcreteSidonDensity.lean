import ConcretePrimeCode
import DyadicPrimeCount
import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Nat.Prime.Infinite

namespace DenseSidon.MixedRadix

def primeWords : Set ℕ := concreteCode.word '' {p | largePrime p}

theorem primeWords_sidon : IsSidon primeWords := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ eq
  exact concreteCode.sidon_words a b c d ha hb hc hd eq

theorem primeWords_infinite : primeWords.Infinite := by
  have h : ({p : ℕ | largePrime p} : Set ℕ).Infinite := by
    intro hf
    obtain ⟨M,bounded⟩ := hf.bddAbove
    obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (max (M+1) (2^50))
    have hm := le_trans (le_max_left _ _) hp
    have hl := le_trans (le_max_right _ _) hp
    have contradiction := bounded (show p ∈ {q | largePrime q} from ⟨pp,hl⟩)
    omega
  apply h.image
  intro p hp r hr eq
  exact concreteCode.word_injective p r hp hr eq

private theorem counted_labels (k N : ℕ) (hk : 1100 ≤ k) (ho : stageCutoff k ≤ N) :
    let L := (8*(k*k))/21
    Nat.primeCounting (2^(L-1)) ≤ (Set.Icc 1 N ∩ primeWords).ncard + 2^50 := by
  classical
  let L := (8*(k*k))/21
  let n := 2^(L-1)
  let S := Nat.primesLE n \ Finset.range (2^50)
  have sq := Nat.mul_le_mul_right k hk
  have lp : 0<L := by dsimp [L]; omega
  have nexp : n<2^L := Nat.pow_lt_pow_right (by decide) (by omega)
  have info {p : ℕ} (hm : p∈S) : largePrime p ∧ p<2^L := by
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hm
    have hi := Nat.mem_primesLE.mp a
    have top : 2^50≤p := Nat.le_of_not_gt (fun h => b (Finset.mem_range.mpr h))
    exact ⟨⟨hi.2,top⟩,lt_of_le_of_lt hi.1 nexp⟩
  have size : S.card ≤ (Set.Icc 1 N ∩ primeWords).ncard := by
    rw [←Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn concreteCode.word
    · intro p hp
      obtain ⟨hprime,below⟩ := info hp
      have hheight := primeHeight_le hprime.1.ne_zero below
        (show 21*L≤8*(k*k) by dsimp [L]; omega)
      have w := concreteCode.word_lt_stage concrete_upper hprime hheight
      exact ⟨⟨concreteCode.word_pos hprime, le_trans (Nat.le_of_lt w) ho⟩,⟨p,hprime,rfl⟩⟩
    · intro p hp r hr eq
      exact concreteCode.word_injective p r (info hp).1 (info hr).1 eq
    · exact (Set.finite_Icc _ _).subset Set.inter_subset_left
  have diff := (Finset.card_le_card_sdiff_add_card (s := Nat.primesLE n) (t := Finset.range (2^50)))
  rw [Nat.primesLE_card_eq_primeCounting,Finset.card_range] at diff
  exact le_trans diff (Nat.add_le_add_right size _)

/-- One infinite Sidon set has the integer Erdős 39 counting bounds simultaneously
for parameters three through eight, throughout the full tail of the natural numbers. -/
theorem erdos39_integer_bounds_through_eight :
    ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
      ∀ d : ℕ, 2 < d → d ≤ 8 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        N^(d-2) ≤ (Set.Icc 1 N ∩ A).ncard^(2*d) := by
  refine ⟨primeWords,primeWords_infinite,primeWords_sidon,?_⟩
  intro d hd h8
  refine ⟨stageCutoff 1100,?_⟩
  intro N hN
  obtain ⟨k,hk,low,high⟩ := stage_window hN
  let L := (8*(k*k))/21
  have sq := Nat.mul_le_mul_right k hk
  have lp : 0<L := by dsimp [L]; omega
  have estimate := DenseSidon.PrimeCount.dyadic (L-1)
  rw [show L-1+1=L by omega] at estimate
  have supply := supply_after_cutoff hk L rfl estimate (counted_labels k N hk low)
  have three := stage_density hk (Nat.le_of_lt high) supply
  have pos : 0<N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) hN
  exact density_through_eight pos hd h8 three

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.primeWords_infinite
#print axioms DenseSidon.MixedRadix.primeWords_sidon
#print axioms DenseSidon.MixedRadix.erdos39_integer_bounds_through_eight
