module
public import FrequencyBudget
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.VecNotation

public section
namespace Erdos132.FiveBridge

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Lexicographic enumeration of the ten unordered pairs of labels. -/
@[expose] def edge : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

private def oriented (z : Bool × Fin 10) : Fin 5 × Fin 5 :=
  if z.1 then (edge z.2).swap else edge z.2

private theorem oriented_injective : Function.Injective oriented := by decide
private theorem oriented_distinct : ∀ z, (oriented z).1 ≠ (oriented z).2 := by decide
private theorem oriented_covers : ∀ x y : Fin 5, x ≠ y → ∃ z, oriented z = (x,y) := by decide

/-- Ordered-pair multiplicity agrees with the count in the ten undirected slots. -/
theorem pairMultiplicity_eq_edge_count (A : Finset Plane) (p : Fin 5 → Plane)
    (hp : Function.Injective p) (hr : ∀ x, x ∈ A ↔ ∃ i, p i = x) (d : ℝ) :
    pairMultiplicity A d =
      (univ.filter (fun k : Fin 10 => dist (p (edge k).1) (p (edge k).2) = d)).card := by
  classical
  let f : Bool × Fin 10 ↪ Plane × Plane :=
    ⟨fun z => (p (oriented z).1, p (oriented z).2), fun u v huv =>
      oriented_injective (Prod.ext (hp (congrArg Prod.fst huv)) (hp (congrArg Prod.snd huv)))⟩
  have hmap : A.offDiag = univ.map f := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h
      obtain ⟨i,rfl⟩ := (hr x).mp hx
      obtain ⟨j,rfl⟩ := (hr y).mp hy
      obtain ⟨z,hz⟩ := oriented_covers i j (fun he => hxy (congrArg p he))
      apply mem_map.mpr
      refine ⟨z,mem_univ _,?_⟩
      change (p (oriented z).1,p (oriented z).2) = (p i,p j)
      rw [hz]
    · intro h
      obtain ⟨z,_,he⟩ := mem_map.mp h
      have hx : p (oriented z).1 = x := congrArg Prod.fst he
      have hy : p (oriented z).2 = y := congrArg Prod.snd he
      exact mem_offDiag.mpr ⟨(hr _).mpr ⟨_,hx⟩, (hr _).mpr ⟨_,hy⟩,
        fun hxy => oriented_distinct z (hp (hx.trans (hxy.trans hy.symm)))⟩
  let G := univ.filter (fun k : Fin 10 => dist (p (edge k).1) (p (edge k).2) = d)
  have he : (univ.filter (fun z : Bool × Fin 10 => dist (f z).1 (f z).2 = d)) =
      (univ : Finset Bool) ×ˢ G := by
    ext ⟨b,k⟩
    simp only [G, mem_filter, mem_product, mem_univ, true_and]
    cases b
    · rfl
    · change dist (p (edge k).2) (p (edge k).1) = d ↔ dist (p (edge k).1) (p (edge k).2) = d
      rw [dist_comm (p (edge k).2) (p (edge k).1)]
  unfold pairMultiplicity
  rw [hmap, filter_map, card_map]
  change (univ.filter (fun z : Bool × Fin 10 => dist (f z).1 (f z).2 = d)).card / 2 = G.card
  rw [he,card_product]
  simp

/-- A hypothetical five-site failure has two positive squared lengths, with
at most four of the ten unordered pairs outside a single length class. -/
theorem five_pattern (A : Finset Plane) (hn : A.card = 5)
    (hrare : (rareDistances A).card < 2) :
    ∃ (p : Fin 5 → Plane) (a b : ℝ) (mask : Fin 10 → Bool),
      Function.Injective p ∧ (∀ x, x ∈ A ↔ ∃ i, p i = x) ∧
      0 < a ∧ 0 < b ∧ (univ.filter (fun k => mask k = true)).card ≤ 4 ∧
      ∀ k, dist (p (edge k).1) (p (edge k).2) ^ 2 = if mask k then b else a := by
  classical
  let iso := (A.equivFinOfCardEq hn).symm
  let p : Fin 5 → Plane := fun i => (iso i).val
  have hp : Function.Injective p := fun _ _ he => iso.injective (Subtype.ext he)
  have hr : ∀ x, x ∈ A ↔ ∃ i, p i = x := by
    intro x
    constructor
    · intro hx
      exact ⟨iso.symm ⟨x,hx⟩, congrArg Subtype.val (iso.apply_symm_apply _)⟩
    · rintro ⟨i,rfl⟩
      exact (iso i).property
  let D := A.offDiag.image (fun z => dist z.1 z.2)
  let len := fun k : Fin 10 => dist (p (edge k).1) (p (edge k).2)
  have hm : ∀ k, len k ∈ D := by
    intro k
    apply mem_image.mpr
    refine ⟨(p (edge k).1,p (edge k).2), mem_offDiag.mpr ⟨(hr _).mpr ⟨_,rfl⟩,
      (hr _).mpr ⟨_,rfl⟩, ?_⟩,rfl⟩
    exact fun h => oriented_distinct (false,k) (hp h)
  have hpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd
    exact dist_pos.mpr (mem_offDiag.mp hxy).2.2
  have hD : D.card ≤ 2 := by
    have h := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
    change D.card < _ at h
    omega
  have hmajor : ∃ a ∈ D, 5 < pairMultiplicity A a := by
    by_contra! h
    have hsub : D ⊆ rareDistances A := by
      intro d hd
      exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,by simpa [hn] using h d hd⟩
    have hone : D.card ≤ 1 := by have := card_le_card hsub; omega
    let a := len 0
    have hall : ∀ k, len k = a := fun k => card_le_one.mp hone _ (hm k) _ (hm 0)
    have hcount : pairMultiplicity A a = 10 := by
      rw [pairMultiplicity_eq_edge_count A p hp hr a]
      change (univ.filter (fun k => len k = a)).card = 10
      simp [hall]
    exact (by have := h a (hm 0); omega : False)
  obtain ⟨a,ha,hfreq⟩ := hmajor
  have hsecond : ∃ b ∈ D, ∀ d ∈ D, d ≠ a → d = b := by
    by_cases h : (D.erase a).Nonempty
    · obtain ⟨b,hb⟩ := h
      refine ⟨b,(mem_erase.mp hb).2,?_⟩
      have hsmall : (D.erase a).card ≤ 1 := by rw [card_erase_of_mem ha]; omega
      exact fun d hd hne => card_le_one.mp hsmall _ (mem_erase.mpr ⟨hne,hd⟩) _ hb
    · exact ⟨a,ha,fun d hd hne => (h ⟨d,mem_erase.mpr ⟨hne,hd⟩⟩).elim⟩
  obtain ⟨b,hb,hs⟩ := hsecond
  let mask := fun k : Fin 10 => decide (len k ≠ a)
  refine ⟨p,a^2,b^2,mask,hp,hr,sq_pos_of_pos (hpos _ ha),sq_pos_of_pos (hpos _ hb),?_,?_⟩
  · have hedge := pairMultiplicity_eq_edge_count A p hp hr a
    change pairMultiplicity A a = (univ.filter (fun k => len k = a)).card at hedge
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10))) (fun k => mask k = true)
    have same : (univ.filter (fun k : Fin 10 => ¬mask k = true)) =
        univ.filter (fun k => len k = a) := by
      ext k
      simp [mask]
    rw [same] at hsum
    simp only [card_univ, Fintype.card_fin] at hsum
    omega
  · intro k
    change len k ^ 2 = if mask k then b^2 else a^2
    by_cases h : len k = a
    · simp [mask,h]
    · have he : mask k = true := by simp [mask,h]
      rw [he,if_pos rfl, hs _ (hm k) h]

end Erdos132.FiveBridge

#print axioms Erdos132.FiveBridge.five_pattern
