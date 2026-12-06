import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

namespace Erdos159AffineGadget

open Finset SimpleGraph
open scoped BigOperators

/-- Count point-line incidences, first at each point and then at the positions
of each line. The position assigned to an incidence may depend on both ends. -/
theorem point_position_incidence_bound {Point Line : Type*}
    (Y : Finset Point) (lines : Finset Line) (incident : Point → Line → Prop)
    [∀ p l, Decidable (incident p l)]
    (slot : Point → Line → Fin 5) (hits : Line → Finset (Fin 5)) (q h : ℕ)
    (regular : ∀ p ∈ Y, (lines.bipartiteAbove incident p).card = q)
    (hit : ∀ p ∈ Y, ∀ l ∈ lines, incident p l → slot p l ∈ hits l)
    (capacity : ∀ l ∈ lines, ∀ j ∈ hits l,
      ((Y.bipartiteBelow incident l).filter (fun p => slot p l = j)).card ≤ h) :
    q * Y.card ≤ h * ∑ l ∈ lines, (hits l).card := by
  have lineBound (l : Line) (hl : l ∈ lines) :
      (Y.bipartiteBelow incident l).card ≤ h * (hits l).card := by
    let assigned := fun (p : Point) (j : Fin 5) => slot p l = j
    have one (p : Point) (hp : p ∈ Y.bipartiteBelow incident l) :
        1 ≤ ((hits l).bipartiteAbove assigned p).card := by
      obtain ⟨inY, onLine⟩ := (Finset.mem_bipartiteBelow incident).mp hp
      exact Finset.card_pos.mpr ⟨slot p l, (Finset.mem_bipartiteAbove assigned).mpr
        ⟨hit p inY l hl onLine, rfl⟩⟩
    have cap (j : Fin 5) (hj : j ∈ hits l) :
        ((Y.bipartiteBelow incident l).bipartiteBelow assigned j).card ≤ h :=
      capacity l hl j hj
    simpa only [Nat.mul_one, Nat.mul_comm h] using
      (Finset.card_mul_le_card_mul assigned one cap)
  calc
    q * Y.card = ∑ _p ∈ Y, q := by simp [Nat.mul_comm]
    _ = ∑ p ∈ Y, (lines.bipartiteAbove incident p).card :=
      Finset.sum_congr rfl (fun p hp => (regular p hp).symm)
    _ = ∑ l ∈ lines, (Y.bipartiteBelow incident l).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incident
    _ ≤ ∑ l ∈ lines, h * (hits l).card := Finset.sum_le_sum lineBound
    _ = h * ∑ l ∈ lines, (hits l).card := by rw [Finset.mul_sum]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem pentagon_independent_card : ∀ S : Finset (Fin 5),
    (∀ i ∈ S, ∀ j ∈ S, ¬ (cycleGraph 5).Adj i j) → S.card ≤ 2 := by
  decide

/-- In the affine gadget there are q² pentagons. Selected core positions are
independent in each pentagon and disjoint from positions hit by selected
outsiders. Under the incidence and position capacities, their combined number
is at most 2q² + 3hq. -/
theorem affine_gadget_independent_upper_bound {Point Line : Type*}
    (Y : Finset Point) (lines : Finset Line) (incident : Point → Line → Prop)
    [∀ p l, Decidable (incident p l)]
    (slot : Point → Line → Fin 5) (hits cores : Line → Finset (Fin 5)) (q h : ℕ)
    (qpos : 0 < q) (small : h ≤ q) (lineCount : lines.card = q ^ 2)
    (regular : ∀ p ∈ Y, (lines.bipartiteAbove incident p).card = q)
    (hit : ∀ p ∈ Y, ∀ l ∈ lines, incident p l → slot p l ∈ hits l)
    (capacity : ∀ l ∈ lines, ∀ j ∈ hits l,
      ((Y.bipartiteBelow incident l).filter (fun p => slot p l = j)).card ≤ h)
    (independent : ∀ l ∈ lines, ∀ i ∈ cores l, ∀ j ∈ cores l, ¬ (cycleGraph 5).Adj i j)
    (avoids : ∀ l ∈ lines, Disjoint (cores l) (hits l)) :
    Y.card + (∑ l ∈ lines, (cores l).card) ≤ 2 * q ^ 2 + 3 * h * q := by
  have incidence := point_position_incidence_bound Y lines incident slot hits q h regular hit capacity
  have localBound (l : Line) (hl : l ∈ lines) :
      q * (cores l).card + h * (hits l).card ≤ 2 * q + 3 * h := by
    have coreBound := pentagon_independent_card (cores l) (independent l hl)
    have together : (cores l).card + (hits l).card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint (avoids l hl)]
      simpa using (cores l ∪ hits l).card_le_univ
    let k := q - h
    have split : q = h + k := by
      dsimp [k]
      omega
    rw [split]
    nlinarith only [Nat.mul_le_mul_left k coreBound, Nat.mul_le_mul_left h together]
  have budget :
      q * (∑ l ∈ lines, (cores l).card) + h * (∑ l ∈ lines, (hits l).card) ≤
      lines.card * (2 * q + 3 * h) := by
    calc
      _ = ∑ l ∈ lines, (q * (cores l).card + h * (hits l).card) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ _l ∈ lines, (2 * q + 3 * h) := Finset.sum_le_sum localBound
      _ = _ := by simp
  rw [lineCount] at budget
  have scaled : (Y.card + (∑ l ∈ lines, (cores l).card)) * q ≤
      (2 * q ^ 2 + 3 * h * q) * q := by
    nlinarith only [incidence, budget]
  exact Nat.le_of_mul_le_mul_right scaled qpos

#print axioms Erdos159AffineGadget.point_position_incidence_bound
#print axioms Erdos159AffineGadget.affine_gadget_independent_upper_bound

end Erdos159AffineGadget
