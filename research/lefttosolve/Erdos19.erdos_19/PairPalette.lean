import Mathlib

namespace W64.PairPalette

open scoped BigOperators

/-- Two distinct lines through a point use disjoint sets of other points. -/
theorem erased_disjoint {n : ℕ} {x : Fin n} {a b : Finset (Fin n)}
    (ha : x ∈ a) (hb : x ∈ b) (h : (a ∩ b).card ≤ 1) :
    Disjoint (a.erase x) (b.erase x) := by
  rw [Finset.disjoint_left]
  intro y hy hz
  have hxy := Finset.card_le_one.mp h y
    (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hz).2⟩)
    x (Finset.mem_inter.mpr ⟨ha, hb⟩)
  exact (Finset.mem_erase.mp hy).1 hxy

/-- Incidence budget at one index. The set P contains its pair neighbors;
    the family L consists of the larger lines through it. -/
theorem incidence_budget {n : ℕ} (x : Fin n) (P : Finset (Fin n))
    (L : Finset (Finset (Fin n))) (hxP : x ∉ P)
    (hthrough : ∀ b ∈ L, x ∈ b) (hlarge : ∀ b ∈ L, 3 ≤ b.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hP : ∀ b ∈ L, Disjoint P (b.erase x)) :
    2 * L.card + P.card + 1 ≤ n := by
  classical
  let U := L.biUnion (fun b => b.erase x)
  have hsep : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun b => b.erase x) := by
    intro a ha b hb hab
    exact erased_disjoint (hthrough a ha) (hthrough b hb) (hlin a ha b hb hab)
  have hu : U.card = ∑ b ∈ L, (b.erase x).card := Finset.card_biUnion hsep
  have h2 : 2 * L.card ≤ U.card := by
    rw [hu]
    calc
      2 * L.card = ∑ _b ∈ L, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ b ∈ L, (b.erase x).card := by
        apply Finset.sum_le_sum
        intro b hb
        rw [Finset.card_erase_of_mem (hthrough b hb)]
        have := hlarge b hb
        omega
  have hpud : Disjoint P U := by
    rw [Finset.disjoint_left]
    intro y hp hu'
    obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hu'
    exact Finset.disjoint_left.mp (hP b hb) hp hyb
  have hsub : P ∪ U ⊆ Finset.univ.erase x := by
    intro y hy
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hy with hp | hu'
    · exact fun e => hxP (e ▸ hp)
    · obtain ⟨b, _, hyb⟩ := Finset.mem_biUnion.mp hu'
      exact (Finset.mem_erase.mp hyb).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hpud, Finset.card_erase_of_mem (Finset.mem_univ _)] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have := x.isLt
  omega

/-- The residual list at a pair after precoloring all larger supports. -/
theorem residual_list {n dx dy : ℕ} (S T : Finset (Fin n))
    (hx : 2 * S.card + dx + 1 ≤ n) (hy : 2 * T.card + dy + 1 ≤ n) :
    dx + dy + 2 ≤ 2 * ((Finset.univ : Finset (Fin n)) \ (S ∪ T)).card := by
  have hU := Finset.card_union_le S T
  have hC := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ T))
  simp only [Finset.card_univ, Fintype.card_fin] at hC
  omega

/-- Pair list sizes dominate line-graph degrees in a subcubic skeleton.
    At an edge with a noncubic endpoint, there is an extra free color. -/
theorem subcubic_slack {dx dy l : ℕ} (hx : dx ≤ 3) (hy : dy ≤ 3)
    (hxy : dx + dy + 2 ≤ 2 * l) :
    dx + dy - 2 ≤ l ∧ (dx + dy ≤ 5 → dx + dy - 2 < l) := by
  omega

end W64.PairPalette
