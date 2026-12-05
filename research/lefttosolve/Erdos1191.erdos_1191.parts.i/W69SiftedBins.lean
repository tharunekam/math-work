import W69Energy
import W69ResidueEnergy

/-! # Prefix energy for finite Sidon sets in sifted residue classes -/

namespace Erdos1191Research

/-- Bins `0, …, k − 1` partition the elements strictly below `k * t`. -/
theorem sum_card_div_bins (F : Finset ℕ) (t k : ℕ) (ht : 0 < t) :
    (∑ j ∈ Finset.range k, (F.filter (fun a => a / t = j)).card) =
      (F.filter fun a => a < k * t).card := by
  classical
  let B (j : ℕ) := F.filter (fun a => a / t = j)
  have hd : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint B := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  change (∑ j ∈ Finset.range k, (B j).card) = _
  rw [← Finset.card_biUnion hd]
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter]
  constructor
  · rintro ⟨j, hj, ha, hq⟩
    exact ⟨ha, (Nat.div_lt_iff_lt_mul ht).mp (hq.trans_lt hj)⟩
  · rintro ⟨ha, hlt⟩
    exact ⟨a / t, (Nat.div_lt_iff_lt_mul ht).mpr hlt, ha, rfl⟩

/-- A set of integers coprime to `m` occupies at most `φ(m)` residue classes. -/
theorem card_residues_le_totient_of_coprime (F : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hcop : ∀ a ∈ F, a.Coprime m) :
    (F.image fun a => a % m).card ≤ m.totient := by
  change (F.image fun a => a % m).card ≤ ((Finset.range m).filter (Nat.Coprime m)).card
  apply Finset.card_le_card
  intro r hr
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hm), ?_⟩
  apply Nat.Coprime.symm
  change (a % m).gcd m = 1
  rw [← Nat.gcd_rec m a]
  exact (hcop a ha).symm

/-- Lower bounds for the prefix counts at `k * t`, together with the occupied
residue classes modulo `m`, control the quadratic energy of `v` on `range N`.
The quotient `(t - 1) / m` is natural-number floor division. -/
theorem sidon_prefix_energy_le_residue_count (F : Finset ℕ) (hF : IsSidon (F : Set ℕ))
    (m t N : ℕ) (hm : 0 < m) (ht : 0 < t) (v : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hfinal : 0 ≤ v N) (hdec : ∀ i < N, v (i + 1) ≤ v i)
    (hprefix : ∀ k ≤ N, c * (∑ i ∈ Finset.range k, v i) ≤ (F.filter fun a => a < k * t).card) :
    c ^ 2 * (∑ i ∈ Finset.range N, v i ^ 2) ≤
      ((F.image fun a => a % m).card : ℝ) * (F.card + 2 * (((t - 1) / m : ℕ) : ℝ)) := by
  let B (j : ℕ) := (F.filter (fun a => a / t = j)).card
  have hp (k : ℕ) (hk : k ≤ N) : 0 ≤ ∑ i ∈ Finset.range k, ((B i : ℝ) - c * v i) := by
    have he : (∑ i ∈ Finset.range k, B i) = (F.filter fun a => a < k * t).card :=
      sum_card_div_bins F t k ht
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, he, sub_nonneg]
    exact hprefix k hk
  calc
    c ^ 2 * (∑ i ∈ Finset.range N, v i ^ 2) = ∑ i ∈ Finset.range N, (c * v i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => (mul_pow c (v i) 2).symm)
    _ ≤ ∑ i ∈ Finset.range N, (B i : ℝ) ^ 2 :=
      W69Energy.prefix_square_energy (fun i => (B i : ℝ)) (fun i => c * v i) N
        (mul_nonneg hc hfinal) (fun i hi => mul_le_mul_of_nonneg_left (hdec i hi) hc) hp
    _ ≤ _ := by
      have hnat := residue_support_bin_energy F hF m t hm ht (Finset.range N)
      change (∑ i ∈ Finset.range N, B i ^ 2) ≤ _ at hnat
      exact_mod_cast hnat

/-- The finite sieve inequality when every retained mark is coprime to `m`. -/
theorem sidon_prefix_energy_le_totient (F : Finset ℕ) (hF : IsSidon (F : Set ℕ))
    (m t N : ℕ) (hm : 0 < m) (ht : 0 < t) (v : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hfinal : 0 ≤ v N) (hdec : ∀ i < N, v (i + 1) ≤ v i)
    (hprefix : ∀ k ≤ N, c * (∑ i ∈ Finset.range k, v i) ≤ (F.filter fun a => a < k * t).card)
    (hcop : ∀ a ∈ F, a.Coprime m) :
    c ^ 2 * (∑ i ∈ Finset.range N, v i ^ 2) ≤
      (m.totient : ℝ) * (F.card + 2 * (((t - 1) / m : ℕ) : ℝ)) := by
  apply (sidon_prefix_energy_le_residue_count F hF m t N hm ht v c hc hfinal hdec hprefix).trans
  have hcard : ((F.image fun a => a % m).card : ℝ) ≤ (m.totient : ℝ) := by
    exact_mod_cast card_residues_le_totient_of_coprime F m hm hcop
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- For a Sidon set of primes the totient bound applies after discarding
the primes dividing the chosen modulus. -/
theorem prime_sidon_prefix_energy_le_totient (F : Finset ℕ) (hF : IsSidon (F : Set ℕ))
    (m t N : ℕ) (hm : 0 < m) (ht : 0 < t) (v : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hfinal : 0 ≤ v N) (hdec : ∀ i < N, v (i + 1) ≤ v i)
    (hprefix : ∀ k ≤ N, c * (∑ i ∈ Finset.range k, v i) ≤ (F.filter fun a => a < k * t).card)
    (hprime : ∀ p ∈ F, p.Prime) (havoid : ∀ p ∈ F, ¬p ∣ m) :
    c ^ 2 * (∑ i ∈ Finset.range N, v i ^ 2) ≤
      (m.totient : ℝ) * (F.card + 2 * (((t - 1) / m : ℕ) : ℝ)) :=
  sidon_prefix_energy_le_totient F hF m t N hm ht v c hc hfinal hdec hprefix
    (fun p hp => (hprime p hp).coprime_iff_not_dvd.mpr (havoid p hp))

end Erdos1191Research
