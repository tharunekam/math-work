import BlockConvolution
import BlockEnvelope

/-! The squarefree terms obtained by appending a new prime block. -/

namespace Fleet687.Bonferroni

open Finset

/-- The union family has one canonical decomposition into its two disjoint supports. -/
theorem mem_joinFamilies_iff {ι : Type*} [DecidableEq ι] {F G : Finset (Finset ι)}
    {P Q T : Finset ι} (sep : Disjoint P Q)
    (left : ∀ A ∈ F, A ⊆ P) (right : ∀ B ∈ G, B ⊆ Q) :
    T ∈ joinFamilies F G ↔ T ⊆ P ∪ Q ∧ T ∩ P ∈ F ∧ T ∩ Q ∈ G := by
  constructor
  · intro ht
    obtain ⟨pair, member, rfl⟩ := mem_image.mp ht
    obtain ⟨hA, hB⟩ := mem_product.mp member
    have parts := recover_join_factors (left _ hA) (right _ hB) sep
    exact ⟨Finset.union_subset_union (left _ hA) (right _ hB), by simpa only [parts.1] using hA,
      by simpa only [parts.2] using hB⟩
  · rintro ⟨inside, ha, hb⟩
    apply mem_image.mpr
    refine ⟨(T ∩ P, T ∩ Q), mem_product.mpr ⟨ha, hb⟩, ?_⟩
    change (T ∩ P) ∪ (T ∩ Q) = T
    ext i
    simp only [mem_union, mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases mem_union.mp (inside h) with hp | hq
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨h, hq⟩

/-- Append one even truncation and exactly one possible extra rank in a new
disjoint block. The two correction families are disjoint by their new-block ranks. -/
theorem extend_block_family {ι : Type*} [DecidableEq ι] (F E : Finset (Finset ι))
    (P Q : Finset ι) (sep : Disjoint P Q) (core : ∀ T ∈ F, T ⊆ P)
    (extra : ∀ T ∈ E, T ⊆ P) (v : ι → ℝ) (k : ℕ) :
    let A := Q.powerset.filter (fun T => T.card ≤ 2*k)
    let B := Q.powersetCard (2*k+1)
    let U := blockTrunc Q v (2*k)
    let M := ∑ T ∈ B, ∏ i ∈ T, v i
    familySum (joinFamilies F A) v = familySum F v * U ∧
    familySum ((joinFamilies E A) ∪ (joinFamilies F B)) v =
      familySum E v * U - familySum F v * M := by
  classical
  let A := Q.powerset.filter (fun T => T.card ≤ 2*k)
  let B := Q.powersetCard (2*k+1)
  have good : ∀ T ∈ A, T ⊆ Q := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  have edge : ∀ T ∈ B, T ⊆ Q := fun _ h => (mem_powersetCard.mp h).1
  have split : Disjoint (joinFamilies E A) (joinFamilies F B) := by
    apply Finset.disjoint_left.mpr
    intro T hA hB
    have low := (mem_filter.mp ((mem_joinFamilies_iff sep extra good).mp hA).2.2).2
    have exact_rank := (mem_powersetCard.mp ((mem_joinFamilies_iff sep core edge).mp hB).2.2).2
    omega
  have evalCore : familySum A v = blockTrunc Q v (2*k) := by
    unfold familySum blockTrunc
    rw [show A = Q.powerset.filter (fun T => T.card ≤ 2*k) from rfl, sum_filter]
  have evalEdge : familySum B v = -(∑ T ∈ B, ∏ i ∈ T, v i) := by
    unfold familySum
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro T hT
    have rank := (mem_powersetCard.mp hT).2
    have sign : (-1 : ℝ)^(2*k+1) = -1 := by simp [pow_succ, pow_mul]
    calc
      _ = ∏ i ∈ T, (-1 : ℝ) * v i := by simp
      _ = (-1 : ℝ)^T.card * ∏ i ∈ T, v i := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = _ := by rw [rank, sign, neg_one_mul]
  dsimp only
  change familySum (joinFamilies F A) v = familySum F v * blockTrunc Q v (2*k) ∧
    familySum ((joinFamilies E A) ∪ (joinFamilies F B)) v =
      familySum E v * blockTrunc Q v (2*k) - familySum F v * (∑ T ∈ B, ∏ i ∈ T, v i)
  constructor
  · rw [familySum_join F A P Q sep core good, evalCore]
  · have add : familySum ((joinFamilies E A) ∪ (joinFamilies F B)) v =
        familySum (joinFamilies E A) v + familySum (joinFamilies F B) v :=
      Finset.sum_union split
    rw [add, familySum_join E A P Q sep extra good, familySum_join F B P Q sep core edge,
      evalCore, evalEdge]
    ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.mem_joinFamilies_iff
#print axioms Fleet687.Bonferroni.extend_block_family
