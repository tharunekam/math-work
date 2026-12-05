import FleetHelpers.VertexLinks
import Mathlib.Data.Finset.Sort

namespace FleetHelpers.InducedSubsetCuts
open Finset FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

/-- Pull a family induced on an arbitrary finite set back to the canonical
vertex type, preserving uniformity and clique avoidance. -/
theorem induced_card_le {V : Type*} [LinearOrder V] (H : Finset (Finset V))
    (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k) (S : Finset V) :
    (H.filter fun e => e ⊆ S).card ≤ Hypergraph.cliqueExtremalNumber S.card r k := by
  classical
  let f : Fin S.card ↪ V := (S.orderEmbOfFin rfl).toEmbedding
  have imageS : (univ : Finset (Fin S.card)).map f = S := map_orderEmbOfFin_univ S rfl
  let G := ((univ : Finset (Fin S.card)).powersetCard r).filter (fun e => e.map f ∈ H)
  have sub : H.filter (fun e => e ⊆ S) ⊆ G.image (·.map f) := by
    intro e he
    obtain ⟨he,hsub⟩ := mem_filter.mp he
    rw [← imageS] at hsub
    obtain ⟨u,_,rfl⟩ := subset_map_iff.mp hsub
    apply mem_image.mpr
    exact ⟨u,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simpa using hu _ he⟩,he⟩,rfl⟩
  have gf : ¬ G.ContainsCompleteHypergraph r k := by
    rintro ⟨Q,hQ,complete⟩
    apply hf
    refine ⟨Q.map f,by rwa [card_map],?_⟩
    intro T hT
    obtain ⟨inc,count⟩ := mem_powersetCard.mp hT
    obtain ⟨u,inside,rfl⟩ := subset_map_iff.mp inc
    rw [card_map] at count
    exact (mem_filter.mp (complete (mem_powersetCard.mpr ⟨inside,count⟩))).2
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [mem_filter,mem_powerset]
  exact ⟨filter_subset _ _,gf⟩

/-- Any old vertex subset yields the exact linear inequality used in the
one-link dual covers: old edges and selected link pairs inside that set
form an induced clique-free family when the added vertex is retained. -/
theorem link_subset_bound {n : Nat} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform 3) (hf : ¬ H.ContainsCompleteHypergraph 3 4) (S : Finset (Fin n)) :
    ((eraseVertex v H 3).filter (fun e => e ⊆ S)).card +
      ((edgeLink v H).filter (fun p => p ⊆ S)).card ≤
      Hypergraph.cliqueExtremalNumber (S.card+1) 3 4 := by
  classical
  let W := insert v (S.map v.succAboveEmb)
  let K := H.filter fun e => e ⊆ W
  have uniform : K.IsUniform 3 := fun e he => hu e (mem_filter.mp he).1
  have small (e : Finset (Fin n)) : e.map v.succAboveEmb ⊆ W ↔ e ⊆ S := by
    constructor
    · intro h x hx
      have gx : v.succAboveEmb x ∈ e.map v.succAboveEmb := mem_map.mpr ⟨x,hx,rfl⟩
      have gx' : v.succAboveEmb x ∈ S.map v.succAboveEmb :=
        (mem_insert.mp (h gx)).resolve_left (Fin.succAbove_ne v x)
      simpa only [mem_map'] using gx'
    · intro h
      exact (map_subset_map.mpr h).trans (subset_insert _ _)
  have plus (e : Finset (Fin n)) : insert v (e.map v.succAboveEmb) ⊆ W ↔ e ⊆ S := by
    rw [insert_subset_iff,small]
    exact and_iff_right (mem_insert_self _ _)
  have del : eraseVertex v K 3 = (eraseVertex v H 3).filter (fun e => e ⊆ S) := by
    ext e
    simp only [K,eraseVertex,mem_filter,small,and_assoc]
  have link : edgeLink v K = (edgeLink v H).filter (fun p => p ⊆ S) := by
    ext p
    simp only [K,edgeLink,mem_filter,plus,and_assoc]
  have size : W.card = S.card+1 := by
    change (insert v (S.map v.succAboveEmb)).card = S.card+1
    rw [card_insert_of_notMem (absent_from_map v S),card_map]
  rw [←del,←link,card_decomposition _ _ uniform,←size]
  exact induced_card_le H hu hf W


/-- Count the additional induced edges acquired when expanding a vertex set. -/
def gained {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (S U : Finset α) : ℕ :=
  (H.hypergraphInduce U \ H.hypergraphInduce S).card

theorem extension_le {α : Type*} [LinearOrder α] (H : Finset (Finset α)) (S U : Finset α)
    (hSU : S ⊆ U) {r k : ℕ} (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k) :
    (H.hypergraphInduce S).card + gained H S U ≤ Hypergraph.cliqueExtremalNumber U.card r k := by
  have sub : H.hypergraphInduce S ⊆ H.hypergraphInduce U := by
    intro e he
    obtain ⟨heH,heS⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨heH,heS.trans hSU⟩
  unfold gained
  calc
    _ = (H.hypergraphInduce U).card := (Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card sub)
    _ ≤ _ := by
      change (H.filter fun e => e ⊆ U).card ≤ _
      exact induced_card_le H hu hf U

theorem one_new {α : Type*} [LinearOrder α] (H : Finset (Finset α)) (S : Finset α)
    (v : α) (hv : v ∉ S) {r k : ℕ} (hu : H.IsUniform r)
    (hf : ¬ H.ContainsCompleteHypergraph r k) :
    (H.hypergraphInduce S).card + gained H S (insert v S) ≤
      Hypergraph.cliqueExtremalNumber (S.card+1) r k := by
  simpa only [card_insert_of_notMem hv] using extension_le H S (insert v S) (subset_insert _ _) hu hf

theorem two_new {α : Type*} [LinearOrder α] (H : Finset (Finset α)) (S : Finset α)
    (v w : α) (hv : v ∉ S) (hw : w ∉ S) (hne : v ≠ w) {r k : ℕ}
    (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k) :
    (H.hypergraphInduce S).card + gained H S (insert v (insert w S)) ≤
      Hypergraph.cliqueExtremalNumber (S.card+2) r k := by
  have fresh : v ∉ insert w S := by simp [hne,hv]
  simpa only [card_insert_of_notMem fresh,card_insert_of_notMem hw] using
    extension_le H S (insert v (insert w S)) ((subset_insert _ _).trans (subset_insert _ _)) hu hf

theorem separate_new {α : Type*} [LinearOrder α] (H : Finset (Finset α)) (S : Finset α)
    (v w : α) (hv : v ∉ S) (hw : w ∉ S) {r k : ℕ}
    (hu : H.IsUniform r) (hf : ¬ H.ContainsCompleteHypergraph r k) :
    2 * (H.hypergraphInduce S).card + gained H S (insert v S) + gained H S (insert w S) ≤
      2 * Hypergraph.cliqueExtremalNumber (S.card+1) r k := by
  have hvBound := one_new H S v hv hu hf
  have hwBound := one_new H S w hw hu hf
  omega

#print axioms link_subset_bound
#print axioms two_new
#print axioms separate_new
end FleetHelpers.InducedSubsetCuts
