import FrequencyBudget
import IndependentFour
import EquilateralMatching
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation

namespace Erdos132.SevenBridge

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Lexicographic enumeration of the twenty-one unordered pairs of labels. -/
@[expose] def edge : Fin 21 → Fin 7 × Fin 7 :=
  ![(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

private def oriented (z : Bool × Fin 21) : Fin 7 × Fin 7 :=
  if z.1 then (edge z.2).swap else edge z.2

private theorem oriented_injective : Function.Injective oriented := by decide
private theorem oriented_distinct : ∀ z, (oriented z).1 ≠ (oriented z).2 := by decide
private theorem oriented_covers : ∀ x y : Fin 7, x ≠ y → ∃ z, oriented z = (x,y) := by decide

/-- Ordered-pair multiplicity agrees with the count in the twenty-one undirected slots. -/
theorem pairMultiplicity_eq_edge_count (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ x, x ∈ A ↔ ∃ i, p i = x) (d : ℝ) :
    pairMultiplicity A d =
      (univ.filter (fun k : Fin 21 => dist (p (edge k).1) (p (edge k).2) = d)).card := by
  classical
  let f : Bool × Fin 21 ↪ Plane × Plane :=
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
  let G := univ.filter (fun k : Fin 21 => dist (p (edge k).1) (p (edge k).2) = d)
  have he : (univ.filter (fun z : Bool × Fin 21 => dist (f z).1 (f z).2 = d)) =
      (univ : Finset Bool) ×ˢ G := by
    ext ⟨b,k⟩
    simp only [G, mem_filter, mem_product, mem_univ, true_and]
    cases b
    · rfl
    · change dist (p (edge k).2) (p (edge k).1) = d ↔ dist (p (edge k).1) (p (edge k).2) = d
      rw [dist_comm (p (edge k).2) (p (edge k).1)]
  unfold pairMultiplicity
  rw [hmap, filter_map, card_map]
  change (univ.filter (fun z : Bool × Fin 21 => dist (f z).1 (f z).2 = d)).card / 2 = G.card
  rw [he,card_product]
  simp

open Erdos132.Seven

/-- Exact correspondence between a list of undirected edges and its adjacency. -/
theorem adj_true_iff (l : List (Fin 7 × Fin 7)) (i j : Fin 7) :
    sevenAdj l i j = true ↔ i ≠ j ∧ ((i,j) ∈ l ∨ (j,i) ∈ l) := by
  induction l with
  | nil => simp [sevenAdj]
  | cons e l ih =>
    rcases e with ⟨a,b⟩
    simp only [sevenAdj, sevenInsert, Bool.or_eq_true, sevenEdge, decide_eq_true_eq,
      ih, List.mem_cons, Prod.mk.injEq]
    tauto

/-- No rare-length graph with at most five edges can avoid four independent
sites when every other distance has one of two distinct squared lengths. -/
theorem four_anchors_of_small_rare_graph (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ x, x ∈ A ↔ ∃ i, p i=x)
    (a b d : ℝ) (hab : a≠b) (hd : 0<d)
    (hm : pairMultiplicity A d ≤ 5)
    (hlen : ∀ i j : Fin 7, i≠j → dist (p i) (p j)≠d →
      Erdos132.PlanarGram.sqDist (p i) (p j)=a ∨ Erdos132.PlanarGram.sqDist (p i) (p j)=b) :
    ∃ q : Fin 4 → Fin 7, Function.Injective q ∧
      ∀ i j : Fin 4, i≠j → Erdos132.PlanarGram.sqDist (p (q i)) (p (q j))=a ∨
        Erdos132.PlanarGram.sqDist (p (q i)) (p (q j))=b := by
  classical
  let G := univ.filter (fun k : Fin 21 => dist (p (edge k).1) (p (edge k).2)=d)
  let l := G.toList.map edge
  have hcard : l.length ≤ 5 := by
    have he := pairMultiplicity_eq_edge_count A p hp hr d
    change pairMultiplicity A d = G.card at he
    simpa [l,← he] using hm
  have hgraph (i j : Fin 7) (hne : i≠j) :
      sevenAdj l i j=true ↔ dist (p i) (p j)=d := by
    rw [adj_true_iff]
    constructor
    · rintro ⟨_,h|h⟩ <;>
        obtain ⟨k,hk,he⟩ := List.mem_map.mp h <;>
        have hh := (mem_filter.mp (Finset.mem_toList.mp hk)).2 <;>
        rw [he] at hh
      · exact hh
      · simpa only [dist_comm (p j) (p i)] using hh
    · intro he
      obtain ⟨⟨z,k⟩,hk⟩ := oriented_covers i j hne
      cases z
      · change edge k=(i,j) at hk
        refine ⟨hne,Or.inl (List.mem_map.mpr ⟨k,Finset.mem_toList.mpr ?_,hk⟩)⟩
        exact mem_filter.mpr ⟨mem_univ _,by simpa only [hk] using he⟩
      · have hk' : edge k=(j,i) := by
          have he' := congrArg Prod.swap hk
          simpa [oriented] using he'
        refine ⟨hne,Or.inr (List.mem_map.mpr ⟨k,Finset.mem_toList.mpr ?_,hk'⟩)⟩
        exact mem_filter.mpr ⟨mem_univ _,by simpa only [hk',dist_comm (p j) (p i)] using he⟩
  rcases independent_four_or_exception l hcard with ⟨q,hq⟩ | ⟨q,hq⟩
  · refine ⟨q,hq.1,?_⟩
    intro i j hij
    apply hlen _ _ (fun h => hij (hq.1 _ _ h))
    intro h
    have ht := (hgraph _ _ (fun e => hij (hq.1 _ _ e))).mpr h
    rw [hq.2 i j hij] at ht
    contradiction
  · exfalso
    have qi : Function.Injective q := hq.1
    let P := p ∘ q
    have Pi : Function.Injective P := hp.comp qi
    let E := sevenAdj [(0,6),(1,5),(2,3),(2,4),(3,4)]
    have H (i j : Fin 7) (hne : i≠j) :
        E i j=true ↔ dist (P i) (P j)=d := by
      change sevenAdj [(0,6),(1,5),(2,3),(2,4),(3,4)] i j=true ↔ _
      rw [← hq.2.2 i j]
      exact hgraph _ _ (qi.ne hne)
    have hrare (i j : Fin 7) (hne : i≠j) (he : E i j=true) :
        Erdos132.PlanarGram.sqDist (P i) (P j)=d^2 := by
      unfold Erdos132.PlanarGram.sqDist
      rw [(H i j hne).mp he]
    have hcommon (i j : Fin 7) (hne : i≠j) (he : E i j=false) :
        Erdos132.PlanarGram.sqDist (P i) (P j)=a ∨ Erdos132.PlanarGram.sqDist (P i) (P j)=b := by
      apply hlen _ _ (qi.ne hne)
      intro h
      have hh := (H i j hne).mpr h
      rw [he] at hh
      contradiction
    let other : Fin 4 → Fin 7 := ![0,6,1,5]
    have oi : Function.Injective other := by decide
    apply equi_two_length_no_matching (P 2) (P 3) (P 4) (d^2) a b
      (sq_pos_of_pos hd) hab
      (hrare 2 3 (by decide) (by decide))
      (hrare 2 4 (by decide) (by decide))
      (hrare 3 4 (by decide) (by decide))
      (P ∘ other) (Pi.comp oi)
    · intro i z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl <;> fin_cases i <;>
        first | exact hcommon _ _ (by decide) (by decide)
    · exact (hrare 0 6 (by decide) (by decide)).trans
        (hrare 1 5 (by decide) (by decide)).symm

end Erdos132.SevenBridge

#print axioms Erdos132.SevenBridge.pairMultiplicity_eq_edge_count
#print axioms Erdos132.SevenBridge.adj_true_iff
#print axioms Erdos132.SevenBridge.four_anchors_of_small_rare_graph
