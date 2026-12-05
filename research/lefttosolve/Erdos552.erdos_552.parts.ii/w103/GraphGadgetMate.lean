import GraphTutte
import MateProjection
import GlobalNormalize

namespace Ramsey552.GraphGadgetMate
open SimpleGraph Finset Ramsey552.RestoreCases Ramsey552.FiniteRestore

variable {V P Q : Type} (G : Gadget V P Q)

/-- Realize the port-and-dummy adjacency as a loopless undirected Mathlib graph. -/
def graph : SimpleGraph (Tok P Q) where
  Adj := Adj G
  symm := ⟨adjSymm G⟩
  loopless := ⟨fun x hx => by
    cases x with
    | inl p => exact G.external p (congrArg G.atPort hx)
    | inr q => exact hx⟩

private theorem enum_length {A : Type} [Finite A] (xs : Enumeration A) :
    xs.elems.length = Nat.card A := by
  classical
  letI := Fintype.ofFinite A
  have all : xs.elems.toFinset = Finset.univ := by ext a; simp [xs.covers]
  rw [← List.toFinset_card_of_nodup xs.nodup, all, Finset.card_univ, Nat.card_eq_fintype_card]

/-- A bound on the number of residual odd components for every token deletion
produces an involutive mate on the very same ports and dummies. -/
theorem mate_of_bounds [Finite P] [Finite Q] (all : Enumeration (Tok P Q))
    (bound : ∀ live : Tok P Q → Prop,
      CanonicalCount.odd (Residual G live) (GlobalNormalize.symm G live)
          (GlobalNormalize.liveEnum all live) ≤
        all.elems.length-(GlobalNormalize.liveEnum all live).elems.length) :
    Nonempty (MateProjection.PerfectMate G) := by
  classical
  have enough (u : Set (Tok P Q)) :
      CanonicalCount.odd (fun x y : {a // a ∉ u} => (graph G).Adj x.val y.val)
        (fun _ _ h => h.symm) (GraphTutte.enumeration {a // a ∉ u}) ≤ u.ncard := by
    let live := fun x => x ∉ u
    let X := Live live
    let adj := Residual G live
    let enum := GlobalNormalize.liveEnum all live
    have same := CountIsomorphism.oddIsomorphism (GlobalNormalize.symm G live) (GlobalNormalize.symm G live)
      (id : X → X) (fun _ _ h => h) (fun x => ⟨x,rfl⟩) (fun _ _ => Iff.rfl)
      enum (GraphTutte.enumeration X)
    have h := bound live
    have left : enum.elems.length = uᶜ.ncard := by
      calc
        enum.elems.length = Nat.card X := enum_length enum
        _ = uᶜ.ncard := Nat.card_coe_set_eq uᶜ
    have size := u.ncard_add_ncard_compl
    have total := enum_length all
    change CanonicalCount.odd adj _ enum ≤ all.elems.length-enum.elems.length at h
    change CanonicalCount.odd adj _ (GraphTutte.enumeration X) ≤ u.ncard
    calc
      _ = CanonicalCount.odd adj (GlobalNormalize.symm G live) enum := same.symm
      _ ≤ all.elems.length-enum.elems.length := h
      _ ≤ u.ncard := by omega
  obtain ⟨M,hM⟩ := GraphTutte.matching_of_bounds (graph G) enough
  have existsOne := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let mate (a : Tok P Q) := Classical.choose (existsOne a).exists
  have ma (a : Tok P Q) : M.Adj a (mate a) := Classical.choose_spec (existsOne a).exists
  refine ⟨⟨mate, fun a => (existsOne (mate a)).unique (ma (mate a)) (ma a).symm,
    fun a => M.adj_sub (ma a)⟩⟩

end Ramsey552.GraphGadgetMate

#print axioms Ramsey552.GraphGadgetMate.mate_of_bounds
