import W390SevenStats
import W390WeightedQuartets
import W390EncodedQuartets

/-! The six-slot complement and fifteen original link digits encode the full
quartet histogram on seven labeled slots. -/

namespace W390SevenCoordinates

open scoped BigOperators

open W251Six W251Encode W251Complement W390EncodedQuartets W390SevenStats

def base (H : Finset (Finset (Fin 7))) : Finset (Finset (Fin 6)) :=
  W390Clone.pull (Fin.castSucc : Fin 6 → Fin 7) H

def baseMask (H : Finset (Finset (Fin 7))) : ℕ := encode (complement (base H))

private def pairTriple (p : ℕ × ℕ) : Finset (Fin 7) :=
  {⟨p.1 % 7, Nat.mod_lt _ (by decide)⟩, ⟨p.2 % 7, Nat.mod_lt _ (by decide)⟩, 6}

private def linkFace (j : ℕ) : Finset (Fin 7) :=
  pairTriple (pairs[j]?.getD (0,0))

private def innerFace (i : ℕ) : Finset (Fin 7) :=
  (faceAt i).image (Fin.castSucc : Fin 6 → Fin 7)

private def oldSlot (q : ℕ × ℕ × ℕ × ℕ) : Finset (Fin 7) :=
  (slotSet q).image (Fin.castSucc : Fin 6 → Fin 7)

private def newSlot (q : ℕ × ℕ × ℕ × ℕ) : Finset (Fin 7) :=
  insert 6 (innerFace q.1)

private def linkDigit (H : Finset (Finset (Fin 7))) (p : ℕ × ℕ) : ℕ :=
  if pairTriple p ∈ H then 1 else 0

def linkMask (H : Finset (Finset (Fin 7))) : ℕ := pack (pairs.map (linkDigit H))

private theorem binary (H : Finset (Finset (Fin 7))) :
    ∀ d ∈ pairs.map (linkDigit H), d ≤ 1 := by
  intro d hd
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hd
  unfold linkDigit
  split <;> decide

theorem linkMask_lt (H : Finset (Finset (Fin 7))) : linkMask H < 2^15 := by
  have h := pack_lt _ (binary H)
  rw [List.length_map] at h
  exact h

private theorem link_bit (H : Finset (Finset (Fin 7))) (i : ℕ) (hi : i < pairs.length) :
    bit (linkMask H) i = if linkFace i ∈ H then 1 else 0 := by
  rw [linkMask, bit_pack _ (binary H)]
  have pick : pairs[i]? = some pairs[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  simp only [List.getElem?_map, pick, Option.map_some, Option.getD_some, linkDigit, linkFace]

private theorem inner_bit (H : Finset (Finset (Fin 7))) (i : ℕ)
    (hi : i < triples.length) (hc : (faceAt i).card = 3) :
    1 - bit (baseMask H) i = if innerFace i ∈ H then 1 else 0 := by
  rw [baseMask, bit_encode _ i hi]
  have hmem : faceAt i ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩
  have iffMem : faceAt i ∈ complement (base H) ↔ innerFace i ∉ H := by
    change faceAt i ∈ Finset.univ.powersetCard 3 \ base H ↔ _
    rw [Finset.mem_sdiff, and_iff_right hmem, base, W390Clone.mem_pull, and_iff_right hc]
    rfl
  by_cases he : innerFace i ∈ H
  · have hn : faceAt i ∉ complement (base H) := fun h => iffMem.mp h he
    simp [hn, he]
  · have hm := iffMem.mpr he
    simp [hm, he]

private theorem newGuards : quartetCoordinates.all (fun (i,j,k,l) => decide
    (i < triples.length ∧ (faceAt i).card = 3 ∧ j < pairs.length ∧ k < pairs.length ∧
      l < pairs.length ∧ (newSlot (i,j,k,l)).card = 4 ∧
      [innerFace i, linkFace j, linkFace k, linkFace l].Nodup ∧
      (newSlot (i,j,k,l)).powersetCard 3 =
        [innerFace i, linkFace j, linkFace k, linkFace l].toFinset)) = true := by
  decide +kernel

private theorem sixCoverage :
    (quadrupleIndices.map slotSet).Nodup ∧
    (quadrupleIndices.map slotSet).toFinset = Finset.univ.powersetCard 4 := by
  decide +kernel

private theorem sevenCoverage :
    ((quadrupleIndices.map oldSlot) ++ (quartetCoordinates.map newSlot)).Nodup ∧
    ((quadrupleIndices.map oldSlot) ++ (quartetCoordinates.map newSlot)).toFinset =
      Finset.univ.powersetCard 4 := by
  decide +kernel

private theorem list_count {α : Type*} [DecidableEq α] (H : Finset α) (l : List α)
    (hl : l.Nodup) :
    (l.toFinset.filter (· ∈ H)).card = (l.map (fun x => if x ∈ H then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    by_cases h : a ∈ H
    · simp [Finset.filter_insert, h, ha, ih hl, Nat.add_comm]
    · simp [Finset.filter_insert, h, ih hl]

private theorem induced_filter (H : Finset (Finset (Fin 7)))
    (hH : H ⊆ Finset.univ.powersetCard 3) (S : Finset (Fin 7)) :
    H.hypergraphInduce S = (S.powersetCard 3).filter (· ∈ H) := by
  ext e
  simp only [Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨he, hsub⟩
    exact ⟨⟨hsub, (Finset.mem_powersetCard.mp (hH he)).2⟩, he⟩
  · rintro ⟨⟨hsub, _⟩, he⟩
    exact ⟨he, hsub⟩

private theorem new_count (H : Finset (Finset (Fin 7))) (hH : H ⊆ Finset.univ.powersetCard 3)
    (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ quartetCoordinates) :
    newSize (baseMask H) (linkMask H) q = (H.hypergraphInduce (newSlot q)).card := by
  obtain ⟨i,j,k,l⟩ := q
  obtain ⟨hi,hci,hj,hk,hl,_,hnd,hfaces⟩ :=
    of_decide_eq_true (List.all_eq_true.mp newGuards (i,j,k,l) hq)
  change 1 - bit (baseMask H) i + bit (linkMask H) j + bit (linkMask H) k +
    bit (linkMask H) l = _
  rw [inner_bit H i hi hci, link_bit H j hj, link_bit H k hk, link_bit H l hl,
    induced_filter H hH, hfaces, list_count _ _ hnd]
  simp [Nat.add_assoc]

theorem eligible (H : Finset (Finset (Fin 7))) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) :
    linkEligible (baseMask H) (linkMask H) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply decide_eq_true
  rw [new_count H hH q hq]
  obtain ⟨i,j,k,l⟩ := q
  obtain ⟨_,_,_,_,_,hc,_,_⟩ :=
    of_decide_eq_true (List.all_eq_true.mp newGuards (i,j,k,l) hq)
  have pos : 0 < ((complement H).hypergraphInduce (newSlot (i,j,k,l))).card :=
    Nat.pos_of_ne_zero (fun hz => hf ⟨newSlot (i,j,k,l), hc, (complement_induced_zero_iff H _).mp hz⟩)
  have sum := four_vertex_card_sum hH _ hc
  omega

private theorem list_sum {α : Type*} [DecidableEq α] (f : α → ℤ) (l : List α) (hl : l.Nodup) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    simp [ha, ih hl]

private theorem old_count (G : Finset (Finset (Fin 6))) (hG : G ⊆ Finset.univ.powersetCard 3)
    (q : ℕ × ℕ × ℕ × ℕ) (hq : q ∈ quadrupleIndices) :
    (G.hypergraphInduce (slotSet q)).card = 4 - W390FlagPenalty.quadSize (encode (complement G)) q := by
  have hx : slotSet q ∈ (quadrupleIndices.map slotSet).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
  rw [sixCoverage.2] at hx
  have hc := (Finset.mem_powersetCard.mp hx).2
  have h := four_vertex_card_sum hG (slotSet q) hc
  rw [quadSize_encode _ (complement_subset G) q hq]
  omega

/-- The base weight sums the permitted six-slot quartets in the original graph. -/
theorem six_weight (G : Finset (Finset (Fin 6))) (hG : G ⊆ Finset.univ.powersetCard 3) :
    W390WeightedQuartets.all weight G = sixWeight (encode (complement G)) := by
  let F := fun S : Finset (Fin 6) => weight (G.hypergraphInduce S).card
  calc
    _ = ((quadrupleIndices.map slotSet).map F).sum := by
      change (∑ S ∈ Finset.univ.powersetCard 4, F S) = _
      rw [list_sum F _ sixCoverage.1, sixCoverage.2]
    _ = _ := by
      unfold sixWeight
      apply congrArg List.sum
      rw [List.map_map]
      apply List.map_congr_left
      intro q hq
      exact congrArg weight (old_count G hG q hq)

/-- Fifteen old quartets and twenty containing slot six account for every
four-set once. The pullback into the first six slots preserves induced counts. -/
theorem seven_weight (H : Finset (Finset (Fin 7))) (hH : H ⊆ Finset.univ.powersetCard 3) :
    W390WeightedQuartets.all weight H = sevenWeight (baseMask H) (linkMask H) := by
  let F := fun S : Finset (Fin 7) => weight (H.hypergraphInduce S).card
  have hinj : Function.Injective (Fin.castSucc : Fin 6 → Fin 7) := fun _ _ hij =>
    Fin.ext (congrArg (fun j : Fin 7 => j.val) hij)
  have hbase : base H ⊆ Finset.univ.powersetCard 3 := W390Clone.pull_uniform _ _
  have old : ((quadrupleIndices.map oldSlot).map F).sum = sixWeight (baseMask H) := by
    unfold sixWeight
    apply congrArg List.sum
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    apply congrArg weight
    exact (W390Clone.induced_card_of_injOn (Fin.castSucc : Fin 6 → Fin 7) H hH
      (slotSet q) hinj.injOn).symm.trans (old_count (base H) hbase q hq)
  have extra : ((quartetCoordinates.map newSlot).map F).sum =
      (quartetCoordinates.map (fun q => weight (newSize (baseMask H) (linkMask H) q))).sum := by
    apply congrArg List.sum
    rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    exact congrArg weight (new_count H hH q hq).symm
  calc
    _ = (((quadrupleIndices.map oldSlot) ++ (quartetCoordinates.map newSlot)).map F).sum := by
      change (∑ S ∈ Finset.univ.powersetCard 4, F S) = _
      rw [list_sum F _ sevenCoverage.1, sevenCoverage.2]
    _ = _ := by
      rw [List.map_append, List.sum_append, old, extra, sevenWeight]

end W390SevenCoordinates
