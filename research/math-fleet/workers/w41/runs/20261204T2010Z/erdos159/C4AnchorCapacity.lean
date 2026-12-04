import Mathlib

/-!
# Capacity of a finite linear set system below the square threshold

The supports of distinct indices meet in at most one point. If every support
has at least `r ≥ 2` points and all supports lie in a set of fewer than `r²`
points, the number of indices is at most the number of points.

This is a set-system helper for the C4-free graph problem. It does not prove
an independence bound with exponent greater than one half.
-/

namespace Erdos159Research

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Supports through one point become pairwise disjoint after erasing it. -/
theorem linear_support_erase_pairwiseDisjoint
    (B : Finset β) (S : β → Finset α) (i : α)
    (hlinear : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (S b ∩ S c).card ≤ 1) :
    (↑(B.filter (fun b => i ∈ S b)) : Set β).PairwiseDisjoint
      (fun b => (S b).erase i) := by
  classical
  intro b hb c hc hbc
  apply Finset.disjoint_left.mpr
  intro x hxb hxc
  have hb' := Finset.mem_filter.mp hb
  have hc' := Finset.mem_filter.mp hc
  have hxb' := Finset.mem_erase.mp hxb
  have hxc' := Finset.mem_erase.mp hxc
  have hix : i = x :=
    Finset.card_le_one.mp (hlinear b hb'.1 c hc'.1 hbc)
      i (Finset.mem_inter.mpr ⟨hb'.2, hc'.2⟩)
      x (Finset.mem_inter.mpr ⟨hxb'.2, hxc'.2⟩)
  exact hxb'.1 hix.symm

/--
At a point `i ∈ T`, each incident support consumes at least `r - 1` distinct
other points. The added one accounts for `i` itself, avoiding any subtraction
of the ambient cardinality.
-/
theorem linear_support_point_capacity
    (B : Finset β) (T : Finset α) (S : β → Finset α) (r : ℕ)
    (hsub : ∀ b ∈ B, S b ⊆ T)
    (hsize : ∀ b ∈ B, r ≤ (S b).card)
    (hlinear : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (S b ∩ S c).card ≤ 1)
    {i : α} (hi : i ∈ T) :
    (B.filter (fun b => i ∈ S b)).card * (r - 1) + 1 ≤ T.card := by
  classical
  have hdisjoint := linear_support_erase_pairwiseDisjoint B S i hlinear
  have hcover :
      (B.filter (fun b => i ∈ S b)).biUnion (fun b => (S b).erase i) ⊆
        T.erase i := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
    have hxb' := Finset.mem_erase.mp hxb
    exact Finset.mem_erase.mpr
      ⟨hxb'.1, hsub b (Finset.mem_filter.mp hb).1 hxb'.2⟩
  have hsum :
      (∑ b ∈ B.filter (fun b => i ∈ S b), ((S b).erase i).card) ≤
        (T.erase i).card := by
    rw [← Finset.card_biUnion hdisjoint]
    exact Finset.card_le_card hcover
  have hlower :
      (B.filter (fun b => i ∈ S b)).card * (r - 1) ≤
        ∑ b ∈ B.filter (fun b => i ∈ S b), ((S b).erase i).card := by
    calc
      _ = ∑ _b ∈ B.filter (fun b => i ∈ S b), r - 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro b hb
        have hb' := Finset.mem_filter.mp hb
        have hcard := Finset.card_erase_add_one hb'.2
        have hsizeb := hsize b hb'.1
        omega
  have hambient := Finset.card_erase_add_one hi
  omega

/-- Below the strict square threshold, at most `r` supports use any point. -/
theorem linear_support_point_degree_le
    (B : Finset β) (T : Finset α) (S : β → Finset α) (r : ℕ)
    (hr : 2 ≤ r)
    (hsub : ∀ b ∈ B, S b ⊆ T)
    (hsize : ∀ b ∈ B, r ≤ (S b).card)
    (hlinear : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (S b ∩ S c).card ≤ 1)
    (hsmall : T.card < r ^ 2) {i : α} (hi : i ∈ T) :
    (B.filter (fun b => i ∈ S b)).card ≤ r := by
  classical
  have hcapacity := linear_support_point_capacity B T S r hsub hsize hlinear hi
  have hrpred : r - 1 + 1 = r := Nat.sub_add_cancel (by omega)
  have hsquare : (r + 1) * (r - 1) + 1 = r ^ 2 := by
    calc
      (r + 1) * (r - 1) + 1 = ((r - 1) + 2) * (r - 1) + 1 := by
        congr 2
        omega
      _ = ((r - 1) + 1) ^ 2 := by ring
      _ = r ^ 2 := by rw [hrpred]
  by_contra h
  have hdegree : r + 1 ≤ (B.filter (fun b => i ∈ S b)).card := by omega
  have hmul := Nat.mul_le_mul_right (r - 1) hdegree
  have hlarge : r ^ 2 ≤ T.card := by
    rw [← hsquare]
    exact (Nat.add_le_add_right hmul 1).trans hcapacity
  omega

/-- Double counting the incidences between indices and their support points. -/
theorem sum_support_card_eq_sum_fiber_card
    (B : Finset β) (T : Finset α) (S : β → Finset α)
    (hsub : ∀ b ∈ B, S b ⊆ T) :
    (∑ b ∈ B, (S b).card) =
      ∑ i ∈ T, (B.filter (fun b => i ∈ S b)).card := by
  classical
  calc
    (∑ b ∈ B, (S b).card) =
        ∑ b ∈ B, ∑ i ∈ T, if i ∈ S b then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      have hfilter : T.filter (fun i => i ∈ S b) = S b := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub b hb h, h⟩⟩
      rw [← Finset.card_filter (fun i => i ∈ S b) T, hfilter]
    _ = ∑ i ∈ T, ∑ b ∈ B, if i ∈ S b then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ i ∈ T, (B.filter (fun b => i ∈ S b)).card := by
      apply Finset.sum_congr rfl
      intro i _hi
      exact (Finset.card_filter (fun b => i ∈ S b) B).symm

/--
Finite linear set systems with support size at least `r ≥ 2` have no more
indices than points whenever the number of points is strictly less than `r²`.
Empty ambient sets and the endpoint `r = 2` are included.
-/
theorem linear_support_card_le_of_card_lt_sq
    (B : Finset β) (T : Finset α) (S : β → Finset α) (r : ℕ)
    (hr : 2 ≤ r)
    (hsub : ∀ b ∈ B, S b ⊆ T)
    (hsize : ∀ b ∈ B, r ≤ (S b).card)
    (hlinear : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (S b ∩ S c).card ≤ 1)
    (hsmall : T.card < r ^ 2) : B.card ≤ T.card := by
  classical
  have hlower : B.card * r ≤ ∑ b ∈ B, (S b).card := by
    calc
      _ = ∑ _b ∈ B, r := by simp
      _ ≤ _ := Finset.sum_le_sum hsize
  have hupper :
      (∑ i ∈ T, (B.filter (fun b => i ∈ S b)).card) ≤ T.card * r := by
    calc
      _ ≤ ∑ _i ∈ T, r := by
        apply Finset.sum_le_sum
        intro i hi
        exact linear_support_point_degree_le B T S r hr hsub hsize hlinear hsmall hi
      _ = _ := by simp
  rw [sum_support_card_eq_sum_fiber_card B T S hsub] at hlower
  exact Nat.le_of_mul_le_mul_right (hlower.trans hupper) (by omega)

end Erdos159Research
