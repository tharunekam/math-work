import Mathlib.Data.Nat.ChineseRemainder

/-!
# A finite form of the Hensley–Richards admissibility cutoff

A cover of the quotient indices by pairwise coprime moduli forces an entire
residue progression to miss any set avoiding one given class in each modulus.
Hensley and Richards, *Primes in intervals*, Acta Arith. 25 (1974), Lemma 5*.
-/

namespace W388.HensleyRichards

theorem translate_quotient_cover (rows : Finset ℕ) (b c : ℕ → ℕ)
    (positive : ∀ q ∈ rows, 0 < q)
    (coprime : Set.Pairwise (↑rows : Set ℕ) Nat.Coprime)
    {p K : ℕ} (covered : ∀ j < K, ∃ q ∈ rows, j ≡ c q [MOD q]) :
    ∃ a < ∏ q ∈ rows, q, ∀ j < K, ∃ q ∈ rows, a + p * j ≡ b q [MOD q] := by
  let off (q : ℕ) := b q + (q * (p * c q) - p * c q)
  have nz : ∀ q ∈ rows, id q ≠ 0 := fun q hq => (positive q hq).ne'
  let pick := Nat.chineseRemainderOfFinset off id rows nz coprime
  refine ⟨pick.val, ?_, ?_⟩
  · simpa using Nat.chineseRemainderOfFinset_lt_prod off id nz coprime
  · intro j hj
    obtain ⟨q, hq, hit⟩ := covered j hj
    refine ⟨q, hq, ?_⟩
    have shift : off q + p * c q = b q + q * (p * c q) := by
      dsimp [off]
      rw [Nat.add_assoc, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (positive q hq))]
    calc
      pick.val + p * j ≡ off q + p * c q [MOD q] :=
        (pick.property q hq).add (hit.mul_left p)
      _ = b q + q * (p * c q) := shift
      _ ≡ b q [MOD q] := by
        simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q (p * c q))).add_left (b q)

theorem absent_progression (rows : Finset ℕ) (b c : ℕ → ℕ)
    (positive : ∀ q ∈ rows, 0 < q)
    (coprime : Set.Pairwise (↑rows : Set ℕ) Nat.Coprime)
    {p K H : ℕ} (hp : 0 < p) (height : H ≤ K * p)
    (covered : ∀ j < K, ∃ q ∈ rows, j ≡ c q [MOD q]) :
    ∃ a < ∏ q ∈ rows, q, ∀ r < p, r ≡ a [MOD ∏ q ∈ rows, q] →
      ∀ n < H, n ≡ r [MOD p] → ∃ q ∈ rows, n ≡ b q [MOD q] := by
  obtain ⟨a, ha, coveredAt⟩ := translate_quotient_cover rows b c positive coprime
      (p := p) covered
  refine ⟨a, ha, ?_⟩
  intro r hr lift n hn hit
  have klt : n / p < K := (Nat.div_lt_iff_lt_mul hp).mpr (hn.trans_le height)
  obtain ⟨q, hq, struck⟩ := coveredAt (n / p) klt
  refine ⟨q, hq, ?_⟩
  have small : Nat.ModEq q r a := lift.of_dvd (Finset.dvd_prod_of_mem id hq)
  have residue : n % p = r := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr] using hit
  calc
    n = r + p * (n / p) := by simpa only [residue] using (Nat.mod_add_div n p).symm
    _ ≡ a + p * (n / p) [MOD q] := small.add_right _
    _ ≡ b q [MOD q] := struck

end W388.HensleyRichards

#print axioms W388.HensleyRichards.translate_quotient_cover
#print axioms W388.HensleyRichards.absent_progression
