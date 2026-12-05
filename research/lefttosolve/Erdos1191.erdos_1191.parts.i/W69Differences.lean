import FormalConjecturesUtil
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Positive differences shared by a family of disjoint windows

The positive-difference counting argument is classical (Erdős and Turán).
The pinned formal-conjectures library already proves uniqueness of a positive
difference and counts ordered pairs in a single finite set. Here the same
difference interval pays for all the disjoint windows simultaneously.
-/

namespace Erdos1191Research

open scoped BigOperators

/-- Distinct positive differences across disjoint windows draw from a single
finite set `D`, even if the windows are arbitrarily far apart. -/
theorem disjoint_window_allowed_differences {ι : Type*} (I : Finset ι)
    (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (W : ι → Finset ℕ) (D : Finset ℕ)
    (hsub : ∀ i ∈ I, W i ⊆ A) (hdisj : (I : Set ι).PairwiseDisjoint W)
    (hallowed : ∀ i ∈ I, ∀ a ∈ W i, ∀ b ∈ W i, b < a → a - b ∈ D) :
    (∑ i ∈ I, (W i).card * ((W i).card - 1)) ≤ 2 * D.card := by
  classical
  let P (i : ι) : Finset (ℕ × ℕ) := ((W i) ×ˢ (W i)).filter fun p => p.2 < p.1
  have hP : (I : Set ι).PairwiseDisjoint P := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    exact Finset.disjoint_left.mp (hdisj hi hj hij)
      (Finset.mem_product.mp (Finset.mem_filter.mp hpi).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hpj).1).1
  have endpoints (p : ℕ × ℕ) (hp : p ∈ I.biUnion P) :
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1 ∧ p.1 - p.2 ∈ D := by
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hab, hlt⟩ := Finset.mem_filter.mp hpi
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact ⟨hsub i hi ha, hsub i hi hb, hlt, hallowed i hi _ ha _ hb hlt⟩
  have hcard : (I.biUnion P).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 - p.2)
    · intro p hp
      exact (endpoints p hp).2.2.2
    · intro p hp q hq heq
      obtain ⟨hpa, hpb, hp_lt, _⟩ := endpoints p hp
      obtain ⟨hqa, hqb, hq_lt, _⟩ := endpoints q hq
      obtain ⟨ha, hb⟩ :=
        Finset.IsSidon.eq_of_tsub hA hpa hpb hqa hqb hp_lt hq_lt heq
      exact Prod.ext ha hb
  have hsum : (∑ i ∈ I, (P i).card) ≤ D.card := by
    simpa only [Finset.card_biUnion hP] using hcard
  calc
    (∑ i ∈ I, (W i).card * ((W i).card - 1)) = ∑ i ∈ I, 2 * (P i).card := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.two_mul_card_product_filter_gt (W i)).symm
    _ = 2 * ∑ i ∈ I, (P i).card := by rw [Finset.mul_sum]
    _ ≤ 2 * D.card := Nat.mul_le_mul_left 2 hsum

/-- If a Sidon set is sampled in disjoint windows of diameter at most `L`,
the sum of the ordered unequal-pair counts in the windows is at most `2 * L`.
The gaps between different windows can be arbitrarily large. -/
theorem disjoint_window_difference_budget {ι : Type*} (I : Finset ι)
    (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (W : ι → Finset ℕ) (L : ℕ)
    (hsub : ∀ i ∈ I, W i ⊆ A) (hdisj : (I : Set ι).PairwiseDisjoint W)
    (hdiam : ∀ i ∈ I, ∀ a ∈ W i, ∀ b ∈ W i, a - b ≤ L) :
    (∑ i ∈ I, (W i).card * ((W i).card - 1)) ≤ 2 * L := by
  have hallowed : ∀ i ∈ I, ∀ a ∈ W i, ∀ b ∈ W i, b < a → a - b ∈ Finset.Icc 1 L := by
    intro i hi a ha b hb hlt
    exact Finset.mem_Icc.mpr ⟨by omega, hdiam i hi a ha b hb⟩
  simpa [Nat.card_Icc] using
    disjoint_window_allowed_differences I A hA W (Finset.Icc 1 L) hsub hdisj hallowed

/-- Any difference already represented by the disjoint prefix `B` is unavailable
to the windows. No ordering between the prefix and the windows is required. -/
theorem disjoint_window_fresh_differences {ι : Type*} (I : Finset ι)
    (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (W : ι → Finset ℕ)
    (D B U : Finset ℕ) (hB : B ⊆ A) (hsub : ∀ i ∈ I, W i ⊆ A)
    (hdisj : (I : Set ι).PairwiseDisjoint W) (hsep : ∀ i ∈ I, Disjoint (W i) B)
    (hallowed : ∀ i ∈ I, ∀ a ∈ W i, ∀ b ∈ W i, b < a → a - b ∈ D)
    (hused : ∀ d ∈ U, ∃ u ∈ B, ∃ v ∈ B, v < u ∧ u - v = d) :
    (∑ i ∈ I, (W i).card * ((W i).card - 1)) ≤ 2 * (D \ U).card := by
  apply disjoint_window_allowed_differences I A hA W (D \ U) hsub hdisj
  intro i hi a ha b hb hlt
  refine Finset.mem_sdiff.mpr ⟨hallowed i hi a ha b hb hlt, ?_⟩
  intro hd
  obtain ⟨u, hu, v, hv, hvu, heq⟩ := hused _ hd
  have hau := (Finset.IsSidon.eq_of_tsub hA (hsub i hi ha) (hsub i hi hb)
    (hB hu) (hB hv) hlt hvu heq.symm).1
  apply Finset.disjoint_left.mp (hsep i hi) ha
  simpa only [hau] using hu

/-- Cauchy–Schwarz converts an ordered unequal-pair budget into a total
population bound. The index set may, for example, index residue classes. -/
theorem population_sq_le_of_pair_budget {ι : Type*} (I : Finset ι) (n : ι → ℕ)
    (K : ℕ) (hK : (∑ i ∈ I, n i * (n i - 1)) ≤ K) :
    (∑ i ∈ I, n i) ^ 2 ≤ I.card * (K + ∑ i ∈ I, n i) := by
  have hcs : (∑ i ∈ I, n i) ^ 2 ≤ I.card * ∑ i ∈ I, n i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) I 1 n
  have hsquare (m : ℕ) : m ^ 2 = m * (m - 1) + m := by
    cases m <;> simp [pow_two, Nat.mul_succ]
  apply hcs.trans (Nat.mul_le_mul_left I.card ?_)
  simp_rw [hsquare]
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add_right hK _

/-- A common pair budget controls the sum of squared bin populations. Each bin
has the same set of color labels, and a pair is counted inside a single color. -/
theorem bin_population_sq_sum_of_pair_budget {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (n : ι → κ → ℕ) (K : ℕ)
    (hK : (∑ i ∈ I, ∑ r ∈ J, n i r * (n i r - 1)) ≤ K) :
    (∑ i ∈ I, (∑ r ∈ J, n i r) ^ 2) ≤ J.card * (K + ∑ i ∈ I, ∑ r ∈ J, n i r) := by
  let pairs (i : ι) := ∑ r ∈ J, n i r * (n i r - 1)
  let pop (i : ι) := ∑ r ∈ J, n i r
  have hrow (i : ι) : (pop i) ^ 2 ≤ J.card * (pairs i + pop i) :=
    population_sq_le_of_pair_budget J (n i) (pairs i) le_rfl
  calc
    (∑ i ∈ I, (∑ r ∈ J, n i r) ^ 2) ≤ ∑ i ∈ I, J.card * (pairs i + pop i) :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = J.card * ((∑ i ∈ I, pairs i) + ∑ i ∈ I, pop i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ J.card * (K + ∑ i ∈ I, ∑ r ∈ J, n i r) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hK _)

/-- All bins and residue classes share the same Sidon difference set `D`.
The cardinal of the color set enters through Cauchy–Schwarz within each bin. -/
theorem residue_bin_population_sq_sum {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (W : ι × κ → Finset ℕ) (D : Finset ℕ)
    (hsub : ∀ p ∈ I ×ˢ J, W p ⊆ A)
    (hdisj : ((I ×ˢ J : Finset (ι × κ)) : Set (ι × κ)).PairwiseDisjoint W)
    (hallowed : ∀ p ∈ I ×ˢ J, ∀ a ∈ W p, ∀ b ∈ W p, b < a → a - b ∈ D) :
    (∑ i ∈ I, (∑ r ∈ J, (W (i, r)).card) ^ 2) ≤
      J.card * (2 * D.card + ∑ i ∈ I, ∑ r ∈ J, (W (i, r)).card) := by
  apply bin_population_sq_sum_of_pair_budget I J (fun i r => (W (i, r)).card) (2 * D.card)
  simpa only [Finset.sum_product] using
    disjoint_window_allowed_differences (I ×ˢ J) A hA W D hsub hdisj hallowed

end Erdos1191Research
