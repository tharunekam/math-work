import W868Draft.FiveFaceCounting
import W868Draft.CriticalRemainder
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
set_option warningAsError true

namespace W868.FiveFace

open SimpleGraph

variable {X : Type*} [DecidableEq X]

def Fold (F : Finset (Finset X)) : Prop :=
  ∃ c : X → Fin 3, ∀ t ∈ F, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c x ≠ c y

def shadow (F : Finset (Finset X)) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ t ∈ F, x ∈ t ∧ y ∈ t
  symm := ⟨fun _ _ h => by
    obtain ⟨n, t, ht, hx, hy⟩ := h
    exact ⟨n.symm, t, ht, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- This separates the incidence argument from the sole graph-geometric
input: every subfamily using at most nine labels already folds. -/
theorem five_faces_of_nine_labels [Fintype X] (F : Finset (Finset X)) (few : F.card ≤ 5)
    (arity : ∀ t ∈ F, t.card = 3)
    (small : ∀ R ⊆ F, (R.biUnion id).card ≤ 9 → Fold R) : Fold F := by
  classical
  let G := shadow F
  suffices good : G.Colorable 3 by
    obtain ⟨c⟩ := good
    exact ⟨c, fun t ht x hx y hy ne => c.valid ⟨ne, t, ht, hx, hy⟩⟩
  by_contra bad
  obtain ⟨s, hard, deletions⟩ := W868.CriticalRemainder.exists_critical_remainder_succ G 2 bad
  let H := G.induce (s : Set X)
  let R := F.filter fun t => 2 ≤ (t ∩ s).card
  have sub : R ⊆ F := Finset.filter_subset _ _
  have inR {t : Finset X} {x y : X} (ht : t ∈ F) (xs : x ∈ s) (ys : y ∈ s)
      (xt : x ∈ t) (yt : y ∈ t) (ne : x ≠ y) : t ∈ R := by
    exact Finset.mem_filter.mpr ⟨ht, Finset.one_lt_card.mpr
      ⟨x, Finset.mem_inter.mpr ⟨xt, xs⟩, y, Finset.mem_inter.mpr ⟨yt, ys⟩, ne⟩⟩
  have minimum (x : X) (hx : x ∈ s) : 3 ≤ (near s R x).card := by
    let u : (s : Set X) := ⟨x,hx⟩
    obtain ⟨_, _, _, low⟩ := deletions u
    let toLabel (y : H.neighborSet u) : ↥(near s R x) := by
      refine ⟨y.val.val, ?_⟩
      let v : (s : Set X) := y.val
      have edge : G.Adj x v.val := y.property
      obtain ⟨ne, t, ht, xt, vt⟩ := edge
      have hr : t ∈ R := inR ht hx v.property xt vt ne
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨hr,xt⟩, ?_⟩
      exact Finset.mem_erase.mpr ⟨ne.symm, Finset.mem_inter.mpr ⟨vt, v.property⟩⟩
    have inj : Function.Injective toLabel := by
      intro a b eq
      exact Subtype.ext (Subtype.ext (congrArg (fun q : ↥(near s R x) => q.val) eq))
    have lim := Nat.card_le_card_of_injective toLabel inj
    have bound : Nat.card (H.neighborSet u) ≤ (near s R x).card := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using lim
    exact low.trans bound
  have relevant (t : Finset X) (ht : t ∈ R) : 2 ≤ (t ∩ s).card :=
    (Finset.mem_filter.mp ht).2
  rcases five_face_count s R ((Finset.card_le_card sub).trans few)
      (fun t ht => arity t (sub ht)) relevant minimum with tiny | cap
  · have bound : Fintype.card ↥(s : Set X) ≤ 3 := by simpa using tiny
    let idx : ↥(s : Set X) ↪ Fin 3 :=
      (Fintype.equivFin ↥(s : Set X)).toEmbedding.trans (Fin.castLEEmb bound)
    exact hard ⟨SimpleGraph.Coloring.mk idx (fun {x y} xy h => xy.ne (idx.injective h))⟩
  · obtain ⟨c, proper⟩ := small R sub cap
    apply hard
    refine ⟨SimpleGraph.Coloring.mk (fun x : (s : Set X) => c x.val) ?_⟩
    intro x y xy
    obtain ⟨ne, t, ht, xt, yt⟩ := xy
    exact proper t (inR ht x.property y.property xt yt ne) x.val xt y.val yt ne

end W868.FiveFace

#print axioms W868.FiveFace.five_faces_of_nine_labels
