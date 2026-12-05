import FleetHelpers.SixVertex

/-! Independent scheduled continuation of W67 generation 1.
   Exact finite obstruction for the (k,r)=(5,3) parameters, not the root.
   The reusable search soundness lemma is from the verified SixVertex module. -/
namespace FleetHelpers.SevenFiveCover

open FleetHelpers.SixVertex (subsetsOfSize canCover canCover_complete)

def triples : List (List Nat) := subsetsOfSize (List.range 7) 3
def quints : List (List Nat) := subsetsOfSize (List.range 7) 5

def hitMask (e : List Nat) : Nat :=
  quints.zipIdx.foldl (fun mask item =>
    if e.all (fun v => item.1.contains v) then mask ||| (1 <<< item.2) else mask) 0

def masks : List Nat :=
  [63,455,729,874,948,7175,11289,13354,14388,19649,21826,22916,
   26184,27280,29472,229383,360473,426026,458804,622785,688450,
   721284,819784,852624,918304,1149953,1217538,1251332,1352712,
   1386512,1454112,1623104,1656960,1724672,1860096]

theorem encoding_correct : triples.map hitMask = masks ∧ quints.length = 21 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_four_cover : canCover 2097151 masks 4 0 = false := by decide

theorem minimum_cover_lower {chosen : List (List Nat)} (h : chosen.Sublist triples)
    (hall : (chosen.map hitMask).foldl (· ||| ·) 0 = 2097151) : 5 ≤ chosen.length := by
  by_cases hshort : chosen.length ≤ 4
  · have hlen : (chosen.map hitMask).length ≤ 4 := by simpa using hshort
    have hsub : (chosen.map hitMask).Sublist masks := by
      rw [← encoding_correct.1]
      exact h.map hitMask
    have hyes := canCover_complete hsub 4 0 hlen hall
    simp [no_four_cover] at hyes
  · omega

def quintAt (i : Fin 21) : List Nat := quints[i.val]!

private theorem quintAt_mem : ∀ i : Fin 21, quintAt i ∈ quints := by decide

set_option maxRecDepth 100000 in
private theorem small_masks : ∀ e ∈ triples, hitMask e < 2^21 := by decide

set_option maxRecDepth 100000 in
private theorem bit_at_quint : ∀ i : Fin 21, ∀ e ∈ triples,
    (hitMask e).testBit i.val = e.all (fun v => (quintAt i).contains v) := by decide

private theorem bit_fold (ms : List Nat) (c i : Nat) :
    (ms.foldl (· ||| ·) c).testBit i = (c.testBit i || ms.any (fun m => m.testBit i)) := by
  induction ms generalizing c with
  | nil => simp
  | cons m ms ih => simp [ih, Bool.or_assoc]

/-- Five missing triples are necessary to destroy every five-clique on seven
vertices. This statement is independent of the bit encoding. -/
theorem every_quint_contains_triple_needs_five {chosen : List (List Nat)}
    (hs : chosen.Sublist triples)
    (hcover : ∀ q ∈ quints, ∃ e ∈ chosen, ∀ v ∈ e, v ∈ q) : 5 ≤ chosen.length := by
  apply minimum_cover_lower hs
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (2^21-1).testBit i
  rw [bit_fold, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 21
  · let j : Fin 21 := ⟨i, hi⟩
    obtain ⟨e, he, hsub⟩ := hcover (quintAt j) (quintAt_mem j)
    have hbit : (hitMask e).testBit i = true := by
      apply (bit_at_quint j e (hs.subset he)).trans
      exact List.all_eq_true.mpr fun v hv => by simpa using hsub v hv
    have ha : (chosen.map hitMask).any (fun m => m.testBit i) = true :=
      List.any_eq_true.mpr ⟨hitMask e, List.mem_map.mpr ⟨e, he, rfl⟩, hbit⟩
    simp [hi, ha]
  · have ha : (chosen.map hitMask).any (fun m => m.testBit i) = false := by
      cases h : (chosen.map hitMask).any (fun m => m.testBit i) with
      | false => rfl
      | true =>
        obtain ⟨m, hm, ht⟩ := List.any_eq_true.mp h
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
        have hpow : 2^21 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
        have hfalse := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small_masks e (hs.subset he)) hpow)
        simp [hfalse] at ht
    simp [hi, ha]

def fiveWitness : List (List Nat) :=
  [[0,1,2],[3,4,5],[3,4,6],[3,5,6],[4,5,6]]

set_option maxRecDepth 100000 in
theorem five_witness_covers_every_quint :
    fiveWitness.Sublist triples ∧ fiveWitness.length = 5 ∧
      ∀ q ∈ quints, ∃ e ∈ fiveWitness, ∀ v ∈ e, v ∈ q := by decide

end FleetHelpers.SevenFiveCover
