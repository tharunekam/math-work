import Mathlib

open Finset

namespace Erdos19Packing

/-- A class hitting three possible holes contributes three double-neighborhood
incidences if it is a singleton, and at least one if it is a pair. Classes of
other sizes are allowed and are omitted from the lower bound. -/
theorem weighted_three_hole_classes {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (S : Finset α) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (covered : ∀ g ∈ G, g ⊆ S)
    (apart : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h)
    (allP : ∀ g ∈ G, ∃ a ∈ g, P a) (allQ : ∀ g ∈ G, ∃ a ∈ g, Q a)
    (allR : ∀ g ∈ G, ∃ a ∈ g, R a) :
    3 * (G.filter (fun g => g.card = 1)).card + (G.filter (fun g => g.card = 2)).card ≤
      (S.filter fun a => P a ∧ Q a).card + (S.filter fun a => P a ∧ R a).card +
      (S.filter fun a => Q a ∧ R a).card := by
  classical
  let pq (g : Finset α) := (g.filter fun a => P a ∧ Q a).card
  let pr (g : Finset α) := (g.filter fun a => P a ∧ R a).card
  let qr (g : Finset α) := (g.filter fun a => Q a ∧ R a).card
  let weight (g : Finset α) := (if g.card = 1 then 3 else 0) + (if g.card = 2 then 1 else 0)
  have localCount (g) (hg : g ∈ G) : weight g ≤ pq g + pr g + qr g := by
    obtain ⟨a, ha, pa⟩ := allP g hg
    obtain ⟨b, hb, qb⟩ := allQ g hg
    obtain ⟨c, hc, rc⟩ := allR g hg
    by_cases one : g.card = 1
    · have uniq := card_le_one.mp one.le
      have ab := uniq a ha b hb
      have ac := uniq a ha c hc
      subst b
      subst c
      have a1 : 0 < pq g := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, pa, qb⟩⟩
      have a2 : 0 < pr g := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, pa, rc⟩⟩
      have a3 : 0 < qr g := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, qb, rc⟩⟩
      have w : weight g = 3 := by simp [weight, one]
      omega
    by_cases two : g.card = 2
    · have w : weight g = 1 := by simp [weight, two]
      rw [w]
      by_cases ab : a = b
      · subst b
        have hit : 0 < pq g := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, pa, qb⟩⟩
        omega
      by_cases ac : a = c
      · subst c
        have hit : 0 < pr g := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, pa, rc⟩⟩
        omega
      by_cases bc : b = c
      · subst c
        have hit : 0 < qr g := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, qb, rc⟩⟩
        omega
      have sub : ({a, b, c} : Finset α) ⊆ g := by
        rw [insert_subset_iff, insert_subset_iff, singleton_subset_iff]
        exact ⟨ha, hb, hc⟩
      have fresh : a ∉ ({b,c} : Finset α) := by simp [ab, ac]
      have wrong := card_le_card sub
      rw [card_insert_of_notMem fresh, card_pair bc, two] at wrong
      omega
    · simp [weight, one, two]
  have noOvercount (test : α → Prop) [DecidablePred test] :
      (∑ g ∈ G, (g.filter test).card) ≤ (S.filter test).card := by
    have dis : (G : Set (Finset α)).PairwiseDisjoint (fun g => g.filter test) := by
      intro g hg h hh ne
      exact disjoint_left.mpr (fun a hag hah =>
        disjoint_left.mp (apart g hg h hh ne) (mem_filter.mp hag).1 (mem_filter.mp hah).1)
    rw [← card_biUnion dis]
    apply card_le_card
    intro a ha
    obtain ⟨g, hg, hag⟩ := mem_biUnion.mp ha
    exact mem_filter.mpr ⟨covered g hg (mem_filter.mp hag).1, (mem_filter.mp hag).2⟩
  calc
    _ = ∑ g ∈ G, weight g := by
      simp [weight, sum_add_distrib, ← sum_filter, Nat.mul_comm]
    _ ≤ ∑ g ∈ G, (pq g + pr g + qr g) := sum_le_sum localCount
    _ = (∑ g ∈ G, pq g) + (∑ g ∈ G, pr g) + ∑ g ∈ G, qr g := by
      rw [sum_add_distrib, sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (noOvercount (fun a => P a ∧ Q a))
      (noOvercount (fun a => P a ∧ R a))) (noOvercount (fun a => Q a ∧ R a))

/-- Count three places per nonempty color class. A singleton leaves two
places empty and a pair leaves one. Disjoint classes count each member once. -/
theorem nonempty_class_count {α : Type*} [DecidableEq α] (G : Finset (Finset α))
    (occupied : ∀ g ∈ G, g.Nonempty)
    (apart : ∀ g ∈ G, ∀ h ∈ G, g ≠ h → Disjoint g h) :
    3 * G.card ≤ (G.biUnion id).card +
      2 * (G.filter (fun g => g.card = 1)).card + (G.filter (fun g => g.card = 2)).card := by
  classical
  have localCount (g) (hg : g ∈ G) :
      3 ≤ g.card + (if g.card = 1 then 2 else 0) + (if g.card = 2 then 1 else 0) := by
    have positive := card_pos.mpr (occupied g hg)
    split_ifs <;> omega
  have dis : (G : Set (Finset α)).PairwiseDisjoint id := by
    intro g hg h hh ne
    exact apart g hg h hh ne
  have count := sum_le_sum (s := G) localCount
  rw [card_biUnion dis]
  simpa [sum_add_distrib, ← sum_filter, Nat.mul_comm] using count

end Erdos19Packing
