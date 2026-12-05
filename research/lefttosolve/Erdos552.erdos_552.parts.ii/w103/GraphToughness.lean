import GraphExpansion
import ExpansionThreshold
import Mathlib

/-! The numerical component argument applied to the components of an induced graph. -/
namespace Ramsey552.GraphToughness

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cut with at least two remaining components has at most half as many
components as deleted vertices, at the stated degree/order threshold. -/
theorem component_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (d : Nat) (lower : ∀ v, d ≤ G.degree v)
    (W : Finset V) (scale : 15*Fintype.card V + 240*d < 16*(d*d))
    (two : 2 ≤ Nat.card (G.induce (↑(Wᶜ : Finset V) : Set V)).ConnectedComponent) :
    2 * Nat.card (G.induce (↑(Wᶜ : Finset V) : Set V)).ConnectedComponent ≤ W.card := by
  classical
  let D : Finset V := Wᶜ
  let H : SimpleGraph D := G.induce (↑D : Set V)
  let K := H.ConnectedComponent
  letI : Finite K := inferInstanceAs (Finite H.ConnectedComponent)
  letI : Fintype K := Fintype.ofFinite K
  let owner : D → K := H.connectedComponentMk
  have owner_surj : Function.Surjective owner := fun c => Quot.exists_rep c
  let rep (c : K) : D := Classical.choose (owner_surj c)
  have rep_owner (c : K) : owner (rep c) = c := Classical.choose_spec (owner_surj c)
  have edge_owner {x y : D} (h : G.Adj x.val y.val) : owner x = owner y :=
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (G := H) h
  let counts (c : K) := ((Finset.univ : Finset D).filter (fun v => owner v = c)).card
  let chosen (A : Finset K) := (Finset.univ : Finset D).filter (fun v => owner v ∈ A)
  let chunk (A : Finset K) : Finset V := (chosen A).image (fun v : D => (v : V))
  have chunk_card (A : Finset K) : (chunk A).card = ∑ c ∈ A, counts c := by
    change ((chosen A).image Subtype.val).card = _
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset D) A owner).symm
  have chunk_cover (A : Finset K) : ∀ x ∈ chunk A, ∀ y, G.Adj x y → y ∈ W ∪ chunk A := by
    intro x hx y hxy
    by_cases hy : y ∈ W
    · exact Finset.mem_union_left _ hy
    · apply Finset.mem_union_right
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      let v : D := ⟨y, Finset.mem_compl.mpr hy⟩
      apply Finset.mem_image.mpr
      refine ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,rfl⟩
      have eq : owner u = owner v := edge_owner hxy
      rw [← eq]
      exact (Finset.mem_filter.mp hu).2
  let keys : List K := (Finset.univ : Finset K).toList
  let parts := keys.map counts
  have klen : parts.length = Fintype.card K := by simp [parts,keys]
  have tot : W.card + parts.sum = Fintype.card V := by
    change W.card + (keys.map counts).sum = _
    rw [← List.sum_toFinset counts (Finset.nodup_toList (Finset.univ : Finset K))]
    change W.card + (Finset.univ.toList.toFinset.sum counts) = _
    rw [Finset.toList_toFinset]
    have all : ∑ c : K, counts c = Fintype.card D := by
      simpa [counts] using
        Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset D) (Finset.univ : Finset K) owner
    rw [all, Fintype.card_coe]
    exact W.card_add_card_compl
  have pos : ∀ a ∈ parts, 0 < a := by
    intro a ha
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    exact Finset.card_pos.mpr ⟨rep c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rep_owner c⟩⟩
  have unions : ∀ L : List Nat, L.Sublist parts →
      ∃ g : Nat, g ≤ W.card + L.sum ∧ d*d*L.sum ≤ g*(d + L.sum) := by
    intro L hL
    obtain ⟨J,sub,rfl⟩ := List.sublist_map_iff.mp hL
    have distinct : J.Nodup := sub.nodup (Finset.nodup_toList _)
    let A := J.toFinset
    have size : (chunk A).card = (J.map counts).sum :=
      (chunk_card A).trans (List.sum_toFinset counts distinct)
    have inc := GraphExpansion.cover_bound G free (chunk A) (W ∪ chunk A) d
      (fun x _ => lower x) (chunk_cover A)
    refine ⟨(W ∪ chunk A).card, ?_, ?_⟩
    · simpa only [← size] using Finset.card_union_le W (chunk A)
    · simpa only [← size] using inc
  let R : Finset V := (Finset.univ : Finset K).image (fun c => (rep c : V))
  have rinj : Function.Injective (fun c => (rep c : V)) := by
    intro a b eq
    have eq' : rep a = rep b := Subtype.ext eq
    exact (rep_owner a).symm.trans ((congrArg owner eq').trans (rep_owner b))
  have rsize : R.card = parts.length := by
    rw [klen]
    simpa only [R,Finset.card_image_of_injective _ rinj, Finset.card_univ]
  have indep : ∀ x ∈ R, ∀ y, G.Adj x y → y ∈ Rᶜ := by
    intro x hx y hxy
    apply Finset.mem_compl.mpr
    intro hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    have eq : owner (rep a) = owner (rep b) := edge_owner hxy
    rw [rep_owner,rep_owner] at eq
    subst b
    exact G.irrefl hxy
  have representatives : ∃ g : Nat, parts.length + g ≤ Fintype.card V ∧
      d*d*parts.length ≤ g*(d + parts.length) := by
    have inc := GraphExpansion.cover_bound G free R Rᶜ d (fun x _ => lower x) indep
    exact ⟨Rᶜ.card, by rw [← rsize]; exact R.card_add_card_compl.le,
      by simpa only [← rsize] using inc⟩
  have two' : 2 ≤ parts.length := by
    rw [klen, ← Nat.card_eq_fintype_card]
    exact two
  have out := Erdos552.ExpansionThreshold.componentBound parts two' pos tot scale unions representatives
  rw [klen, ← Nat.card_eq_fintype_card] at out
  exact out

end Ramsey552.GraphToughness

#print axioms Ramsey552.GraphToughness.component_bound
