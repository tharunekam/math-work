module
prelude

public import PartitionPositiveAPI

public section

namespace PartitionTailProgression

theorem proper_filter_card {α : Type} (f : Fintype α) (p : α → Prop) (dec : DecidablePred p)
    (yes no : α) (hy : p yes) (hn : ¬ p no) :
    0 < Finset.card (@Finset.filter α p dec (@Finset.univ α f)) ∧
    Finset.card (@Finset.filter α p dec (@Finset.univ α f)) < @Fintype.card α f := by
  let memFilter (x : α) := @Finset.mem_filter α p dec (@Finset.univ α f) x
  constructor
  · exact Finset.card_pos.mpr ⟨yes, (memFilter yes).mpr ⟨@Finset.mem_univ α f yes, hy⟩⟩
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨@Finset.subset_univ α f _, ?_⟩
    intro heq
    let member (s : Finset α) := @Membership.mem α (Finset α)
      (@SetLike.instMembership (Finset α) α (@Finset.instSetLike α)) s no
    have hm := Eq.mpr (congrArg member heq) (@Finset.mem_univ α f no)
    exact hn ((memFilter no).mp hm).2

theorem partition_counts_strict (n : Nat) (hn : 1 < n) :
    0 < Finset.card (Nat.Partition.distincts n) ∧
      Finset.card (Nat.Partition.distincts n) < @Fintype.card (Nat.Partition n) (Nat.Partition.instFintype n) := by
  have hn0 : n ≠ 0 := by omega
  let allOnes : Nat.Partition n := @Nat.Partition.mk n (Multiset.replicate n 1)
    (fun {i} hi => (Multiset.eq_of_mem_replicate hi) ▸ Nat.zero_lt_one)
    ((@Multiset.sum_replicate Nat Nat.instAddCommMonoid n 1).trans (Nat.mul_one n))
  apply @proper_filter_card (Nat.Partition n) (Nat.Partition.instFintype n)
    (fun c => Multiset.Nodup (Nat.Partition.parts c))
    (fun c => @Multiset.nodupDecidable Nat instDecidableEqNat (Nat.Partition.parts c))
    (Nat.Partition.indiscrete n) allOnes
  · rw [Nat.Partition.indiscrete_parts hn0]
    exact Multiset.nodup_singleton n
  · intro hnd
    have hone := (Multiset.nodup_iff_count_le_one.mp hnd) 1
    change Multiset.count 1 (Multiset.replicate n 1) ≤ 1 at hone
    rw [Multiset.count_replicate_self] at hone
    exact Nat.not_lt_of_ge hone hn

theorem partition_modulus_pos (n : Nat) (hn : 1 < n) :
    0 < @Fintype.card (Nat.Partition n) (Nat.Partition.instFintype n) * Finset.card (Nat.Partition.distincts n) *
      (@Fintype.card (Nat.Partition n) (Nat.Partition.instFintype n) - Finset.card (Nat.Partition.distincts n)) := by
  have h := partition_counts_strict n hn
  exact Nat.mul_pos (Nat.mul_pos (Nat.lt_trans h.1 h.2) h.1) (Nat.sub_pos_of_lt h.2)

end PartitionTailProgression
