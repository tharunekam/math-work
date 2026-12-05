import PairPalette

open Finset

namespace Erdos19Packing

/-- Across the pencils of a line x every other hitting line A consumes
    |A|-1 outside points in exactly one pencil.  No rank bound is used. -/
theorem weighted_blocker_capacity {n : ℕ} (K : Finset (Finset (Fin n)))
    {x : Finset (Fin n)} (hx : x ∈ K)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) :
    (∑ A ∈ (K.erase x).filter (fun A => (x ∩ A).Nonempty), (A.card - 1)) ≤
      x.card * (n - x.card) := by
  classical
  let T := (K.erase x).filter (fun A => (x ∩ A).Nonempty)
  let P (v : Fin n) := T.filter (fun A => v ∈ A)
  have data (A) (h : A ∈ T) : A ≠ x ∧ A ∈ K ∧ (x ∩ A).Nonempty :=
    ⟨(mem_erase.mp (mem_filter.mp h).1).1, (mem_erase.mp (mem_filter.mp h).1).2,
      (mem_filter.mp h).2⟩
  have pencil (v : Fin n) (hv : v ∈ x) :
      (∑ A ∈ P v, (A.card - 1)) ≤ n - x.card := by
    have apart : (P v : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase v) := by
      intro A ha B hb ne
      exact W64.PairPalette.erased_disjoint (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (linear A (data A (mem_filter.mp ha).1).2.1 B (data B (mem_filter.mp hb).1).2.1 ne)
    have outside : (P v).biUnion (fun A => A.erase v) ⊆ univ \ x := by
      intro y hy
      obtain ⟨A,ha,hyA⟩ := mem_biUnion.mp hy
      obtain ⟨hT,hvA⟩ := mem_filter.mp ha
      have hd := W64.PairPalette.erased_disjoint hvA hv (linear A (data A hT).2.1 x hx (data A hT).1)
      exact mem_sdiff.mpr ⟨mem_univ _,fun hyx => disjoint_left.mp hd hyA
        (mem_erase.mpr ⟨(mem_erase.mp hyA).1,hyx⟩)⟩
    calc
      _ = ∑ A ∈ P v, (A.erase v).card := sum_congr rfl
        (fun A ha => (card_erase_of_mem (mem_filter.mp ha).2).symm)
      _ = ((P v).biUnion (fun A => A.erase v)).card := (card_biUnion apart).symm
      _ ≤ ((univ : Finset (Fin n)) \ x).card := card_le_card outside
      _ = _ := by rw [card_sdiff_of_subset (subset_univ x), card_univ, Fintype.card_fin]
  have identity : (∑ v ∈ x, ∑ A ∈ P v, (A.card - 1)) = ∑ A ∈ T, (A.card - 1) := by
    simp only [P, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro A ha
    have hc : (x ∩ A).card = 1 := le_antisymm
      (linear x hx A (data A ha).2.1 (data A ha).1.symm) (card_pos.mpr (data A ha).2.2)
    have hinter : x.filter (· ∈ A) = x ∩ A := by ext y; simp
    rw [← sum_filter]
    simp [hinter, hc]
  calc
    _ = ∑ v ∈ x, ∑ A ∈ P v, (A.card - 1) := identity.symm
    _ ≤ ∑ _v ∈ x, (n - x.card) := sum_le_sum pencil
    _ = _ := by simp

/-- In a failed deletion coloring of a minimum line, at least t² mobile
    blockers have size exactly t, even with unbounded maximum line size. -/
theorem minimum_mobile_count {n t : ℕ} (T S : Finset (Finset (Fin n)))
    (hr : 2 ≤ t) (ht : t ≤ n) (rank : ∀ A ∈ T, t ≤ A.card)
    (sub : S ⊆ T) (hit : n ≤ T.card) (many : 2 * n ≤ S.card + T.card)
    (budget : (∑ A ∈ T, (A.card - 1)) ≤ t * (n - t)) :
    t * t ≤ (S.filter fun A => A.card = t).card := by
  classical
  let L := S.filter fun A => A.card ≠ t
  have capacity : (t - 1) * T.card + L.card ≤ ∑ A ∈ T, (A.card - 1) := by
    have countL : (∑ A ∈ T, if A ∈ L then (1 : ℕ) else 0) = L.card := by
      rw [← sum_filter]
      have heq : T.filter (· ∈ L) = L := by
        ext A
        exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub (mem_filter.mp h).1,h⟩⟩
      simp [heq]
    calc
      _ = ∑ A ∈ T, ((t - 1) + if A ∈ L then 1 else 0) := by
        rw [sum_add_distrib, countL]
        simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro A ha
        have := rank A ha
        by_cases h : A ∈ L
        · have hne : A.card ≠ t := (mem_filter.mp h).2
          simp only [if_pos h]
          omega
        · simp only [if_neg h, Nat.add_zero]
          omega
  have split := S.card_filter_add_card_filter_not (fun A => A.card = t)
  change (S.filter fun A => A.card = t).card + L.card = S.card at split
  have fresh := capacity.trans budget
  have hshift : (t - 1) * T.card = (t - 2) * T.card + T.card := by
    rw [← Nat.succ_mul, show (t - 2).succ = t - 1 by omega]
  have low := Nat.mul_le_mul_left (t - 2) hit
  have splitN : (t - 2) * n + 2 * n = t * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hr]
  have room : t * (n - t) + t * t = t * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ht]
  omega

end Erdos19Packing
