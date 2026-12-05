import FleetHelpers.SixOrbit
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! Six-vertex incidence rows connecting the omission search to actual three-uniform families. -/

namespace FleetHelpers.SixRegisteredRows

open Finset FleetHelpers.SixOrbit

abbrev Row := Finset (Fin 6) × (Nat × Nat)

def rows : List Row := [
  ({0,1,2}, (7, 1)),
  ({0,1,3}, (25, 2)),
  ({0,1,4}, (42, 4)),
  ({0,1,5}, (52, 8)),
  ({0,2,3}, (193, 16)),
  ({0,2,4}, (322, 32)),
  ({0,2,5}, (388, 64)),
  ({0,3,4}, (584, 128)),
  ({0,3,5}, (656, 256)),
  ({0,4,5}, (800, 512)),
  ({1,2,3}, (3073, 1024)),
  ({1,2,4}, (5122, 2048)),
  ({1,2,5}, (6148, 4096)),
  ({1,3,4}, (9224, 8192)),
  ({1,3,5}, (10256, 16384)),
  ({1,4,5}, (12320, 32768)),
  ({2,3,4}, (17472, 65536)),
  ({2,3,5}, (18560, 131072)),
  ({2,4,5}, (20736, 262144)),
  ({3,4,5}, (25088, 524288))
]

def quads : List (Finset (Fin 6)) := [{0,1,2,3}, {0,1,2,4}, {0,1,2,5}, {0,1,3,4}, {0,1,3,5}, {0,1,4,5}, {0,2,3,4}, {0,2,3,5}, {0,2,4,5}, {0,3,4,5}, {1,2,3,4}, {1,2,3,5}, {1,2,4,5}, {1,3,4,5}, {2,3,4,5}]
def quad (i : Fin 15) : Finset (Fin 6) := quads[i.val]?.getD ∅
def triple (i : Fin 20) : Finset (Fin 6) := ((rows[i.val]?).getD (∅,0,0)).1

def omitted (H : Finset (Finset (Fin 6))) := rows.filter fun a => decide (a.1 ∉ H)
def chosen (H : Finset (Finset (Fin 6))) := (omitted H).map Prod.snd

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem table :
    rows.map Prod.snd = candidates ∧ (rows.map Prod.fst).Nodup ∧
    (rows.map Prod.fst).toFinset = (univ : Finset (Fin 6)).powersetCard 3 ∧
    (rows.map Prod.fst).toFinset.card = 20 ∧ (∀ a ∈ rows, a.2.1 < 2^15) := by decide +kernel

private theorem qtable (i : Fin 15) : (quad i).card = 4 ∧
    ∀ e ∈ (quad i).powersetCard 3, rows.any
      (fun a => decide (a.1 = e) && a.2.1.testBit i.val) = true := by
  revert i
  decide +kernel

private theorem ttable (i : Fin 20) : rows.any (fun a => decide (a.1 = triple i)) = true ∧
    ∀ a ∈ rows, a.2.2.testBit i.val = decide (a.1 = triple i) := by
  revert i
  decide +kernel

private theorem or_bits (l : List (Nat × Nat)) (f : Nat × Nat → Nat) (c i : Nat) :
    (l.foldl (fun b a => b ||| f a) c).testBit i =
      (c.testBit i || l.any (fun a => (f a).testBit i)) := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.or_assoc]

private theorem chosen_sub (H : Finset (Finset (Fin 6))) : (chosen H).Sublist candidates := by
  rw [← table.1]
  exact (List.filter_sublist (p := fun a : Row => decide (a.1 ∉ H)) (l := rows)).map Prod.snd

private theorem project_filter (l : List Row) (H : Finset (Finset (Fin 6))) :
    (l.filter (fun a => decide (a.1 ∉ H))).map Prod.fst =
      (l.map Prod.fst).filter (fun e => decide (e ∉ H)) := by
  rw [List.filter_map]
  rfl

private theorem omitted_count (H : Finset (Finset (Fin 6))) (hu : H.IsUniform 3)
    (size : H.card = 14) : (chosen H).length = 6 := by
  let l := rows.map Prod.fst
  have sub : H ⊆ l.toFinset := by
    intro e he
    rw [show l.toFinset = _ from table.2.2.1]
    exact mem_powersetCard.mpr ⟨subset_univ _, hu e he⟩
  have eq : (l.filter (fun e => decide (e ∉ H))).toFinset = l.toFinset \ H := by
    ext e
    simp
  have count : (l.toFinset \ H).card = (l.filter (fun e => decide (e ∉ H))).length := by
    calc
      _ = (l.filter (fun e => decide (e ∉ H))).toFinset.card := congrArg Finset.card eq.symm
      _ = _ := List.toFinset_card_of_nodup ((show l.Nodup from table.2.1).filter _)
  have total : l.toFinset.card = 20 := table.2.2.2.1
  have part : (l.toFinset \ H).card + 14 = 20 := by
    simpa only [size, total] using card_sdiff_add_card_eq_card sub
  have six : (l.filter (fun e => decide (e ∉ H))).length = 6 := by rw [← count]; omega
  have same := congrArg List.length (project_filter rows H)
  simp only [List.length_map] at same
  change (omitted H).length = (l.filter (fun e => decide (e ∉ H))).length at same
  change ((omitted H).map Prod.snd).length = 6
  rw [List.length_map, same, six]

private theorem cover_bits (H : Finset (Finset (Fin 6))) (hf : ¬ H.ContainsCompleteHypergraph 3 4) :
    (chosen H).foldl (fun c (p : Nat × Nat) => c ||| p.1) 0 = 32767 := by
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (2^15-1).testBit i
  rw [or_bits, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 15
  · let j : Fin 15 := ⟨i, hi⟩
    have hn : ¬ (quad j).powersetCard 3 ⊆ H := fun h => hf ⟨quad j, (qtable j).1, h⟩
    obtain ⟨e, he, hmiss⟩ : ∃ e ∈ (quad j).powersetCard 3, e ∉ H := by
      by_contra! h
      exact hn h
    obtain ⟨a, ha, hab⟩ := List.any_eq_true.mp ((qtable j).2 e he)
    obtain ⟨ae, high⟩ := Bool.and_eq_true_iff.mp hab
    have ae' := of_decide_eq_true ae
    have hm : a ∈ omitted H := List.mem_filter.mpr ⟨ha, by simpa [ae'] using hmiss⟩
    have yes : (chosen H).any (fun p => p.1.testBit i) = true :=
      List.any_eq_true.mpr ⟨a.2, List.mem_map.mpr ⟨a, hm, rfl⟩, high⟩
    simp [hi, yes]
  · have no : (chosen H).any (fun p => p.1.testBit i) = false := by
      cases h : (chosen H).any (fun p => p.1.testBit i) with
      | false => rfl
      | true =>
        obtain ⟨p, hp, high⟩ := List.any_eq_true.mp h
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        have bound := table.2.2.2.2 a (List.mem_filter.mp ha).1
        have pw : 2^15 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
        have low := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound pw)
        simp [low] at high
    simp [hi, no]

/-- The present-edge bit at each lexicographic triple is exactly membership in H. -/
theorem mask_spec (H : Finset (Finset (Fin 6))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) (size : H.card = 14) :
    ∃ m ∈ orbitMasks, ∀ i : Fin 20, m.testBit i.val = decide (triple i ∈ H) := by
  refine ⟨_, mask_mem_of_cover (chosen_sub H) (omitted_count H hu size) (cover_bits H hf), ?_⟩
  intro i
  have tops : ∀ j : Fin 20, (1048575 : Nat).testBit j.val = true := by decide
  have top := tops i
  rw [Nat.testBit_xor, top, or_bits]
  by_cases h : triple i ∈ H
  · have no : (chosen H).any (fun p => p.2.testBit i.val) = false := by
      cases eq : (chosen H).any (fun p => p.2.testBit i.val) with
      | false => rfl
      | true =>
        obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp eq
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hr, hm⟩ := List.mem_filter.mp ha
        have e := (ttable i).2 a hr
        have same : a.1 = triple i := of_decide_eq_true (e ▸ hb)
        simp [same, h] at hm
    simp [no,h]
  · obtain ⟨a, ha, he⟩ := List.any_eq_true.mp (ttable i).1
    have same := of_decide_eq_true he
    have hm : a ∈ omitted H := List.mem_filter.mpr ⟨ha, by simpa [same] using h⟩
    have high : a.2.2.testBit i.val = true := by rw [(ttable i).2 a ha]; simp [same]
    have yes : (chosen H).any (fun p => p.2.testBit i.val) = true :=
      List.any_eq_true.mpr ⟨a.2, List.mem_map.mpr ⟨a, hm, rfl⟩, high⟩
    simp [yes,h]

end FleetHelpers.SixRegisteredRows
