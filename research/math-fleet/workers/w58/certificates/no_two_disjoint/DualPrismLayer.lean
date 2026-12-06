import DualPrismRelative

/-! Within-layer tests on the low 24 bits of a relative mask. -/

namespace MathFleet.W58.DualPrismLayer

open NoTwoIncidenceCNF DualPrismCertificate DualPrismGraph DualPrismMask DualPrismRelative

def support (a : Nat) : Finset (Fin 24) :=
  Finset.univ.filter fun k => a.testBit k.val = true

private theorem eq_of_support {a b : Nat} (ha : a < 2^24) (hb : b < 2^24)
    (h : support a = support b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 24
  · let k : Fin 24 := ⟨j, hj⟩
    have he : k ∈ support a ↔ k ∈ support b := by rw [h]
    apply Bool.eq_iff_iff.mpr
    simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and, k] using he
  · have hp : (2:Nat)^24 ≤ 2^j := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hp),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hp)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small_masks :
    (support 0 = ∅ ∧ atMostTwo 0 = true ∧ zeroOrTwo 0 = true) ∧
    (∀ i : Fin 24, let p := (2:Nat)^i.val
      p < 2^24 ∧ support p = {i} ∧ atMostTwo p = true) ∧
    (∀ i j : Fin 24, i ≠ j → let p := (2:Nat)^i.val ||| 2^j.val
      p < 2^24 ∧ support p = {i,j} ∧ atMostTwo p = true ∧ zeroOrTwo p = true) := by
  decide +kernel

private theorem small_card (a : Nat) (ha : a < 2^24) (hc : (support a).card ≤ 2) :
    atMostTwo a = true ∧
      ((support a).card = 0 ∨ (support a).card = 2 → zeroOrTwo a = true) := by
  by_cases hz : (support a).card = 0
  · have h : a = 0 := eq_of_support ha (by decide)
      ((Finset.card_eq_zero.mp hz).trans small_masks.1.1.symm)
    rw [h]
    exact ⟨small_masks.1.2.1, fun _ => small_masks.1.2.2⟩
  by_cases ho : (support a).card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ho
    obtain ⟨hb, hs, ht⟩ := small_masks.2.1 i
    have h := eq_of_support ha hb (hi.trans hs.symm)
    exact ⟨by simpa only [h] using ht, fun he => by omega⟩
  have ht : (support a).card = 2 := by omega
  obtain ⟨i,j,hij,hset⟩ := Finset.card_eq_two.mp ht
  obtain ⟨hb,hs,hm,he⟩ := small_masks.2.2 i j hij
  have h := eq_of_support ha hb (hset.trans hs.symm)
  exact ⟨by simpa only [h] using hm, fun _ => by simpa only [h] using he⟩

def starMask (u : Nat) : Nat := bits (dualPairs.map (meets u))

noncomputable def star (H : SimpleGraph (Cube 5)) (upper : Bool) (u : Fin 8) :
    Finset (Fin 24) :=
  Finset.univ.filter fun k =>
    meets u.val (dual k) = true ∧ graphEmpty H (number (horizontal k upper)) = true

noncomputable def corner (H : SimpleGraph (Cube 5)) (upper : Bool) (v : Fin 16) :
    Finset (Fin 24) :=
  Finset.univ.filter fun k =>
    (fixedAt v.val (dual k).1 && fixedAt v.val (dual k).2) = true ∧
      graphEmpty H (number (horizontal k upper)) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem layer_chart :
    (∀ u : Fin 8, starMask u.val < 2^24 ∧
      ∀ k : Fin 24, (starMask u.val).testBit k.val = meets u.val (dual k)) ∧
    (∀ v : Fin 16, atCorner v.val < 2^24 ∧ ∀ k : Fin 24,
      (atCorner v.val).testBit k.val = (fixedAt v.val (dual k).1 && fixedAt v.val (dual k).2)) ∧
    (∀ (k l : Fin 24) (upper : Bool), number (horizontal k upper) =
      number (horizontal l upper) → k = l) ∧
    (∀ (v : Fin 16) (k : Fin 24) (upper : Bool),
      (fixedAt v.val (dual k).1 && fixedAt v.val (dual k).2) = true →
      let f := number (horizontal k upper)
      f < (squares 5).length ∧ v.val + (if upper then 16 else 0) ∈ corners (squareAt 5 f)) := by
  decide +kernel

theorem corner_card (H : SimpleGraph (Cube 5)) (hi : GraphIncidenceAtMostTwo H)
    (upper : Bool) (v : Fin 16) : (corner H upper v).card ≤ 2 := by
  let e : Fin 24 ↪ Nat :=
    ⟨fun k => number (horizontal k upper), fun _ _ h => layer_chart.2.2.1 _ _ upper h⟩
  let x := v.val + (if upper then 16 else 0)
  have hs : (corner H upper v).map e ⊆ graphEmptyIncidence H x := by
    intro f hf
    obtain ⟨k, hk, he⟩ := Finset.mem_map.mp hf
    subst f
    obtain ⟨hm, hempty⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨hnum, hcorner⟩ := layer_chart.2.2.2 v k upper hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnum, hcorner, hempty⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_map] at hc
  have hx : x < 2^5 := by
    have hv := v.isLt
    cases upper <;> simp [x] <;> omega
  exact hc.trans (hi x hx)

theorem admissible_of_star_counts (H : SimpleGraph (Cube 5)) (upper : Bool) (a : Nat)
    (hr : Represents H upper a) (hi : GraphIncidenceAtMostTwo H)
    (hs : ∀ u : Fin 8, (star H upper u).card = 0 ∨ (star H upper u).card = 2) :
    admissible a = true := by
  have hstar (u : Fin 8) : zeroOrTwo (a &&& starMask u.val) = true := by
    obtain ⟨hb, ht⟩ := layer_chart.1 u
    have he : support (a &&& starMask u.val) = star H upper u := by
      ext k
      simp only [support, star, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.testBit_and, hr k, ht k, Bool.and_eq_true]
      tauto
    have hcard := hs u
    rw [← he] at hcard
    exact (small_card _ (Nat.and_lt_two_pow a hb) (by omega)).2 hcard
  have hcorner (v : Fin 16) : atMostTwo (a &&& atCorner v.val) = true := by
    obtain ⟨hb, ht⟩ := layer_chart.2.1 v
    have he : support (a &&& atCorner v.val) = corner H upper v := by
      ext k
      simp only [support, corner, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.testBit_and, hr k, ht k, Bool.and_eq_true]
      tauto
    have hc := corner_card H hi upper v
    rw [← he] at hc
    exact (small_card _ (Nat.and_lt_two_pow a hb) hc).1
  unfold admissible
  rw [star_masks_geometry, corner_masks_geometry, Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hd
    subst d
    exact hstar ⟨u, List.mem_range.mp hu⟩
  · apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hd
    subst d
    exact hcorner ⟨v, List.mem_range.mp hv⟩

#print axioms corner_card
#print axioms admissible_of_star_counts

end MathFleet.W58.DualPrismLayer
