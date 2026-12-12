import PrimeBlockInjection

/-! A finite upper bound for the same first moment as the registered Erdős 358
lower bound. A block is specified by its length and its first odd prime. Two
successive odd primes differ by at least two, so the length also imposes a
triangular correction on the largest admissible first prime. -/

namespace Erdos358PrimeBlocks

open Finset

/-- Consecutive terms of the odd-prime enumeration are at least two apart. -/
theorem odd_prime_gap (a : ℕ) :
    Nat.nth Nat.Prime (a+1) + 2 ≤ Nat.nth Nat.Prime (a+1+1) := by
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (show a+1 < a+1+1 by omega)
  change Nat.nth Nat.Prime (a+1) < Nat.nth Nat.Prime (a+1+1) at hs
  have hp := Nat.add_two_le_nth_prime (a+1)
  have hq := Nat.add_two_le_nth_prime (a+1+1)
  obtain ⟨u,hu⟩ := (Nat.prime_nth_prime (a+1)).odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := (Nat.prime_nth_prime (a+1+1)).odd_of_ne_two (by omega)
  omega

theorem odd_prime_span (a i : ℕ) :
    Nat.nth Nat.Prime (a+1) + 2*i ≤ Nat.nth Nat.Prime (a+i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := odd_prime_gap (a+i)
    have e : a + (i+1) + 1 = a + i + 1 + 1 := by omega
    rw [e]
    omega

/-- A length-`j` block starting at prime `p` weighs at least
`j * (p+j-1)`, the sum of the first `j` odd integers starting at `p`. -/
theorem block_weight_lower (a j : ℕ) :
    j * (Nat.nth Nat.Prime (a+1) + (j-1)) ≤ total (a+j) - total a := by
  have hs : total (a+j) - total a =
      ∑ i ∈ range j, Nat.nth Nat.Prime (a+i+1) := by
    simp [total, sum_range_add]
  rw [hs]
  have hsum : (∑ i ∈ range j, (Nat.nth Nat.Prime (a+1) + 2*i)) ≤
      ∑ i ∈ range j, Nat.nth Nat.Prime (a+i+1) :=
    sum_le_sum fun i _ => odd_prime_span a i
  rw [sum_add_distrib, ← mul_sum] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  have htri := sum_range_id_mul_two j
  rw [Nat.mul_comm _ 2] at htri
  rw [Nat.mul_add, ← htri]
  exact hsum

/-- Count each block by its length and first prime. The equality of the two
coordinates recovers the left and right cuts. -/
theorem card_le_odd_prime_counting_sum (x : ℕ) :
    (blocks x).card ≤ ∑ j ∈ Icc 1 ((x-1).sqrt),
      ((Nat.primesLE ((x-1)/j - (j-1))).erase 2).card := by
  classical
  let targets : Finset (Σ _j : ℕ, ℕ) := (Icc 1 ((x-1).sqrt)).sigma
    fun j => (Nat.primesLE ((x-1)/j - (j-1))).erase 2
  let key (q : ℕ × ℕ) : Σ _j : ℕ, ℕ :=
    ⟨q.2-q.1, Nat.nth Nat.Prime (q.1+1)⟩
  calc
    (blocks x).card ≤ targets.card := by
      apply card_le_card_of_injOn key
      · rintro ⟨a,b⟩ h
        obtain ⟨_,hab,hw⟩ := mem_filter.mp h
        change a<b at hab
        change total b - total a < x at hw
        let j := b-a
        have hj : 0<j := by dsimp [j]; omega
        have he : a+j=b := by dsimp [j]; omega
        have hlow := block_weight_lower a j
        rw [he] at hlow
        have hmul : j*(Nat.nth Nat.Prime (a+1)+(j-1)) ≤ x-1 := by omega
        have hp := Nat.prime_nth_prime (a+1)
        have hpp := hp.pos
        have hmin : j ≤ Nat.nth Nat.Prime (a+1)+(j-1) := by omega
        have hlen := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left j hmin).trans hmul)
        have hd : Nat.nth Nat.Prime (a+1)+(j-1) ≤ (x-1)/j :=
          (Nat.le_div_iff_mul_le hj).mpr (by simpa only [Nat.mul_comm j] using hmul)
        change (⟨j, Nat.nth Nat.Prime (a+1)⟩ : Σ _j : ℕ, ℕ) ∈ targets
        have hodd := Nat.add_two_le_nth_prime (a+1)
        apply mem_sigma.mpr
        refine ⟨mem_Icc.mpr ⟨hj,hlen⟩, ?_⟩
        change Nat.nth Nat.Prime (a+1) ∈
          (Nat.primesLE ((x-1)/j - (j-1))).erase 2
        exact mem_erase.mpr ⟨by omega,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
      · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd hk
        have hl : b-a=d-c := congrArg Sigma.fst hk
        have hp : Nat.nth Nat.Prime (a+1) = Nat.nth Nat.Prime (c+1) :=
          congrArg (fun u : Σ _j : ℕ, ℕ => u.2) hk
        have he := Nat.nth_injective Nat.infinite_setOfPred_prime hp
        have h₁ : a<b := (mem_filter.mp hab).2.1
        have h₂ : c<d := (mem_filter.mp hcd).2.1
        exact Prod.ext (by omega) (by omega)
    _ = _ := by simp [targets, card_sigma]

theorem card_le_prime_counting_sum (x : ℕ) :
    (blocks x).card ≤ ∑ j ∈ Icc 1 ((x-1).sqrt),
      Nat.primeCounting ((x-1)/j - (j-1)) := by
  apply (card_le_odd_prime_counting_sum x).trans
  apply sum_le_sum
  intro j _
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact card_le_card (erase_subset _ _)

end Erdos358PrimeBlocks
