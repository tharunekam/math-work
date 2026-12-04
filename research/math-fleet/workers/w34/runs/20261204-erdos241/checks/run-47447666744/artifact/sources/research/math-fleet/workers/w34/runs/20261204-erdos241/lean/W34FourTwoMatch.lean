import W34FourTwoFamily

/-!
# Matchings through two fixed signed coordinates

The unmarked positive labels form a disjoint family over the blocks through the
fixed pair. The same holds independently for the negative labels.
-/

open scoped BigOperators

namespace W34FourTwoMatch

open W34Signed W34FourTwoFamily
open W34PackingFamily (Block)

def through (A : Finset ℕ) (t : ℤ) (I J : Finset ℕ) : Finset Block :=
  (blocks A t).filter (fun B => I ⊆ B.1 ∧ J ⊆ B.2)

def remaining (pos : Bool) (I J : Finset ℕ) (B : Block) : Finset ℕ :=
  if pos then B.1 \ I else B.2 \ J

def used (pos : Bool) (A : Finset ℕ) (t : ℤ) (I J : Finset ℕ) : Finset ℕ :=
  (through A t I J).biUnion (remaining pos I J)

theorem mem_through {A I J : Finset ℕ} {B : Block} {t : ℤ} :
    B ∈ through A t I J ↔ B ∈ blocks A t ∧ I ⊆ B.1 ∧ J ⊆ B.2 :=
  Finset.mem_filter

theorem remaining_pairwise {A I J : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    (hc : I.card + J.card = 2) (pos : Bool) :
    (↑(through A t I J) : Set Block).PairwiseDisjoint (remaining pos I J) := by
  intro B hB C hC hne
  obtain ⟨hb, hib, hjb⟩ := mem_through.mp hB
  obtain ⟨hd, hic, hjc⟩ := mem_through.mp hC
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  cases pos with
  | false =>
    have h₁ := Finset.mem_sdiff.mp hz
    have h₂ := Finset.mem_sdiff.mp hz'
    apply hne
    apply blocks_eq_of_fixed_three hB3 hb hd hib hic
      (Finset.insert_subset_iff.mpr ⟨h₁.1, hjb⟩)
      (Finset.insert_subset_iff.mpr ⟨h₂.1, hjc⟩)
    rw [Finset.card_insert_of_notMem h₁.2]
    omega
  | true =>
    have h₁ := Finset.mem_sdiff.mp hz
    have h₂ := Finset.mem_sdiff.mp hz'
    apply hne
    apply blocks_eq_of_fixed_three hB3 hb hd
      (Finset.insert_subset_iff.mpr ⟨h₁.1, hib⟩)
      (Finset.insert_subset_iff.mpr ⟨h₂.1, hic⟩) hjb hjc
    rw [Finset.card_insert_of_notMem h₁.2]
    omega

theorem used_subset_pool (pos : Bool) (A : Finset ℕ) (t : ℤ) (I J : Finset ℕ) :
    used pos A t I J ⊆ A \ (I ∪ J) := by
  intro z hz
  rcases Finset.mem_biUnion.mp hz with ⟨B, hB, hz⟩
  obtain ⟨hb, hi, hj⟩ := mem_through.mp hB
  obtain ⟨hPA, hQA, _, _, hdisj, _⟩ := mem_blocks.mp hb
  cases pos with
  | false =>
    rcases Finset.mem_sdiff.mp hz with ⟨hzQ, hnJ⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨hQA hzQ, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with hzI | hzJ
    · exact Finset.disjoint_left.mp hdisj (hi hzI) hzQ
    · exact hnJ hzJ
  | true =>
    rcases Finset.mem_sdiff.mp hz with ⟨hzP, hnI⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨hPA hzP, ?_⟩
    intro h
    rcases Finset.mem_union.mp h with hzI | hzJ
    · exact hnI hzI
    · exact Finset.disjoint_left.mp hdisj hzP (hj hzJ)

theorem card_used {A I J : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    (hc : I.card + J.card = 2) (pos : Bool) :
    (used pos A t I J).card = (if pos then 4 - I.card else 2 - J.card) *
      (through A t I J).card := by
  calc
    _ = ∑ B ∈ through A t I J, (remaining pos I J B).card :=
      Finset.card_biUnion (remaining_pairwise hB3 t hc pos)
    _ = (through A t I J).card * (if pos then 4 - I.card else 2 - J.card) := by
      apply Finset.sum_const_nat
      intro B hB
      obtain ⟨hb, hi, hj⟩ := mem_through.mp hB
      obtain ⟨_, _, hp, hq, _⟩ := mem_blocks.mp hb
      cases pos with
      | false => exact (Finset.card_sdiff_of_subset hj).trans (by rw [hq])
      | true => exact (Finset.card_sdiff_of_subset hi).trans (by rw [hp])
    _ = _ := Nat.mul_comm _ _

theorem sum_used {A I J : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    (hc : I.card + J.card = 2) (pos : Bool) (x : ℕ → ℝ) :
    ∑ i ∈ used pos A t I J, x i =
      ∑ B ∈ through A t I J, ∑ i ∈ remaining pos I J B, x i :=
  Finset.sum_biUnion (remaining_pairwise hB3 t hc pos)

theorem positive_capacity {A I J : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    (hc : I.card + J.card = 2) (hpool : (A \ (I ∪ J)).card = A.card - 2) :
    (4 - I.card) * (through A t I J).card ≤ A.card - 2 := by
  have h := Finset.card_le_card (used_subset_pool true A t I J)
  rw [card_used hB3 t hc, hpool] at h
  exact h

theorem pair_pool_card {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A)
    (hij : i ≠ j) : (A \ {i,j}).card = A.card - 2 := by
  have hsub : ({i,j} : Finset ℕ) ⊆ A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · simpa only [h] using hi
    · simpa only [Finset.mem_singleton.mp h] using hj
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hij]

theorem pp_capacity {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    2 * (through A t {i,j} ∅).card ≤ A.card - 2 := by
  have hc := Finset.card_pair hij
  have hpair := pair_pool_card hi hj hij
  simpa [hc] using positive_capacity (I := {i,j}) (J := ∅) hB3 t (by simp [hc]) (by simpa using hpair)

theorem nn_capacity {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    4 * (through A t ∅ {i,j}).card ≤ A.card - 2 := by
  have hpair := pair_pool_card hi hj hij
  simpa using positive_capacity (I := ∅) (J := {i,j}) hB3 t
    (by simp [Finset.card_pair hij]) (by simpa using hpair)

theorem pn_capacity {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    3 * (through A t {i} {j}).card ≤ A.card - 2 := by
  have hp : (A \ (({i} : Finset ℕ) ∪ {j})).card = A.card - 2 := by
    simpa only [Finset.singleton_union] using pair_pool_card hi hj hij
  simpa using positive_capacity (I := {i}) (J := {j}) hB3 t (by simp) hp

end W34FourTwoMatch
