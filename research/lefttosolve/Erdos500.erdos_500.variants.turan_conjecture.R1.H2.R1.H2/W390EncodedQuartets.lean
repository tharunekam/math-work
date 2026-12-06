import W390FlagPenaltyCore
import W390BlowupCounts

/-! Interpret the fifteen encoded quartet tests as actual induced subgraphs. -/

namespace W390EncodedQuartets

open W251Encode W251Six W251Complement W390FlagPenalty

/-- The first two distinct faces in a guard span its four vertices. -/
def slotSet (q : ℕ × ℕ × ℕ × ℕ) : Finset (Fin 6) :=
  faceAt q.1 ∪ faceAt q.2.1

private theorem card_filter_list {α : Type*} [DecidableEq α] (H : Finset α)
    (l : List α) (hl : l.Nodup) :
    (l.toFinset.filter (· ∈ H)).card = (l.map (fun x => if x ∈ H then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    by_cases h : a ∈ H
    · simp [Finset.filter_insert, h, ha, ih hl, Nat.add_comm]
    · simp [Finset.filter_insert, h, ih hl]

private theorem induced_filter (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ Finset.univ.powersetCard 3) (S : Finset (Fin 6)) :
    H.hypergraphInduce S = (S.powersetCard 3).filter (· ∈ H) := by
  ext e
  simp only [Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨he, hsub⟩
    exact ⟨⟨hsub, (Finset.mem_powersetCard.mp (hH he)).2⟩, he⟩
  · rintro ⟨⟨hsub, _⟩, he⟩
    exact ⟨he, hsub⟩

/-- Each guard uses the four distinct faces of a four-element set. -/
private theorem guards_correct :
    quadrupleIndices.all (fun (i, j, k, l) => decide
      (i < triples.length ∧ j < triples.length ∧ k < triples.length ∧ l < triples.length ∧
        (faceAt i ∪ faceAt j).card = 4 ∧
        [faceAt i, faceAt j, faceAt k, faceAt l].Nodup ∧
        (faceAt i ∪ faceAt j).powersetCard 3 = [faceAt i, faceAt j, faceAt k, faceAt l].toFinset)) =
      true := by
  decide +kernel

/-- All fifteen four-subsets occur exactly once in the guard order. -/
private theorem coverage :
    (quadrupleIndices.map slotSet).Nodup ∧
    (quadrupleIndices.map slotSet).toFinset = Finset.univ.powersetCard 4 := by
  decide +kernel

theorem quadSize_encode (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ Finset.univ.powersetCard 3) (q : ℕ × ℕ × ℕ × ℕ)
    (hq : q ∈ quadrupleIndices) :
    quadSize (encode H) q = (H.hypergraphInduce (slotSet q)).card := by
  obtain ⟨i, j, k, l⟩ := q
  obtain ⟨hi, hj, hk, hl, _, hnd, hfaces⟩ :=
    of_decide_eq_true (List.all_eq_true.mp guards_correct (i, j, k, l) hq)
  change bit (encode H) i + bit (encode H) j + bit (encode H) k + bit (encode H) l =
    (H.hypergraphInduce (faceAt i ∪ faceAt j)).card
  rw [induced_filter H hH, hfaces, card_filter_list _ _ hnd,
    bit_encode H i hi, bit_encode H j hj, bit_encode H k hk, bit_encode H l hl]
  simp [Nat.add_assoc]

private theorem slot_card (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ quadrupleIndices) :
    (slotSet q).card = 4 := by
  have hx : slotSet q ∈ (quadrupleIndices.map slotSet).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)
  rw [coverage.2] at hx
  exact (Finset.mem_powersetCard.mp hx).2

theorem nonempty_complement (G : Finset (Finset (Fin 6)))
    (hf : ¬ G.ContainsCompleteHypergraph 3 4) :
    nonemptyQuads (encode (complement G)) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply decide_eq_true
  rw [quadSize_encode _ (complement_subset G) q hq]
  apply Nat.pos_of_ne_zero
  intro hz
  exact hf ⟨slotSet q, slot_card q hq, (complement_induced_zero_iff G _).mp hz⟩

private theorem length_filter_bits {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : p a <;> simp [ha, ih, Nat.add_comm]

/-- A three-edge encoded complement quartet is exactly a one-edge host quartet. -/
theorem three_complement (G : Finset (Finset (Fin 6)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    threeQuartets (encode (complement G)) = (W390.singleFour G).card := by
  let B := W390.singleFour G
  have allBad : ((quadrupleIndices.map slotSet).toFinset.filter (· ∈ B)) = B := by
    rw [coverage.2]
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨And.right, fun h => ⟨(W390.mem_singleFour.mp h).1, h⟩⟩
  calc
    _ = (quadrupleIndices.map (fun q =>
        if quadSize (encode (complement G)) q == 3 then 1 else 0)).sum :=
      length_filter_bits _ _
    _ = ((quadrupleIndices.map slotSet).map (fun S => if S ∈ B then 1 else 0)).sum := by
      apply congrArg List.sum
      rw [List.map_map]
      apply List.map_congr_left
      intro q hq
      have hc := slot_card q hq
      have hs := four_vertex_card_sum hG (slotSet q) hc
      have iffThree : quadSize (encode (complement G)) q = 3 ↔ slotSet q ∈ B := by
        rw [quadSize_encode _ (complement_subset G) q hq]
        change _ ↔ slotSet q ∈ W390.singleFour G
        rw [W390.mem_singleFour, and_iff_right hc]
        omega
      by_cases hb : slotSet q ∈ B
      · simp [Function.comp_apply, iffThree.mpr hb, hb]
      · have hn : quadSize (encode (complement G)) q ≠ 3 := fun h => hb (iffThree.mp h)
        simp [Function.comp_apply, hn, hb]
    _ = ((quadrupleIndices.map slotSet).toFinset.filter (· ∈ B)).card :=
      (card_filter_list B _ coverage.1).symm
    _ = _ := congrArg Finset.card allBad

end W390EncodedQuartets
