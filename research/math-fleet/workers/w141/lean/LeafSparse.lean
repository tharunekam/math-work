import LeafCore
import LeafCounting
import SecondLayer

/-! The second-layer incidence bound for the actual graph. Restricting to an
arbitrary subset of leaves preserves the parent-label and four-path obstructions. -/

namespace W141.LeafPaths

open SimpleGraph Finset

section

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degreeIn_eq_induced (S : Finset V) (x : ↥S) :
    degreeIn G S x.val = (G.induce (S : Set V)).degree x := by
  classical
  have eq := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce
    (G := G) (s := (S : Set V)) x)
  have filter : S.filter (G.Adj x.val) = G.neighborFinset x.val ∩ S := by
    ext y
    simp [and_comm]
  simp [card_neighborFinset_eq_degree] at eq
  rw [degreeIn_eq_card, filter]
  have changeInstance (H : SimpleGraph ↥S) (z : ↥S)
      (I J : Fintype (H.neighborSet z)) :
      @SimpleGraph.degree _ H z I = @SimpleGraph.degree _ H z J := by
    rw [Subsingleton.elim I J]
  exact eq.symm.trans (changeInstance _ _ _ _)

theorem leaf_degreeIn_le_three (v : V) (regular : ∀ w, G.degree w = 4)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x)
    (S : Finset V) (sub : S ⊆ secondLayer G v) {x : V} (hx : x ∈ S) :
    degreeIn G S x ≤ 3 := by
  obtain ⟨_, p, vp, px⟩ := (layer_membership G v).mp (sub hx)
  have inc : S.filter (G.Adj x) ⊆ (G.neighborFinset x).erase p := by
    intro y hy
    obtain ⟨hs, xy⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_erase.mpr
    refine ⟨?_, (G.mem_neighborFinset x y).mpr xy⟩
    rintro rfl
    exact (layer_away G v triangle (sub hs)).2 vp
  have upper := Finset.card_le_card inc
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x p).mpr px.symm),
    card_neighborFinset_eq_degree, regular x] at upper
  exact (degreeIn_eq_card G S x).le.trans upper

theorem secondLayer_incidence (v : V) (regular : ∀ w, G.degree w = 4)
    (square : ¬cycleGraph 4 ⊑ G) (eight : ¬cycleGraph 8 ⊑ G)
    (triangle : ∀ p x, G.Adj v p → G.Adj p x → ¬G.Adj v x) :
    incidence G (secondLayer G v) (secondLayer G v) ≤ 24 := by
  classical
  have bound := sparse_of_no_branching_core G (secondLayer G v)
  rw [twelve_leaves G v regular square] at bound
  apply bound
  intro S sub minimum x hx
  by_contra failure
  let F := G.induce (S : Set V)
  let leaf (t : ↥S) : ↥(secondLayer G v) := ⟨t.val, sub t.property⟩
  let parent (t : ↥S) := rootParent G v square (leaf t)
  have noSquare : ¬cycleGraph 4 ⊑ F := fun copy => square
    (copy.trans (show F ⊑ G from ⟨SimpleGraph.Copy.induce G (S : Set V)⟩))
  have sep : ∀ {d e f : ↥S}, F.Adj d e → F.Adj d f → parent e = parent f → e = f := by
    intro d e f de df eq
    have same : leaf e = leaf f := distinct_neighbor_groups G v square
      (layer_away G v triangle (sub d.property)) de df eq
    apply Subtype.ext
    exact congrArg (fun z : ↥(secondLayer G v) => z.val) same
  have paths : ∀ {a b c d e : ↥S}, F.Adj a b → F.Adj b c → F.Adj c d →
      F.Adj d e → [a,b,c,d,e].Nodup → parent a = parent e := by
    intro a b c d e ab bc cd de nd
    by_contra groups
    obtain ⟨va, pa⟩ := rootParent_edges G v square (leaf a)
    obtain ⟨ve, pe⟩ := rootParent_edges G v square (leaf e)
    apply eight
    apply cycle_of_leaf_path G va ve pa pe.symm groups ab bc cd de
    · change [a.val,b.val,c.val,d.val,e.val].Nodup
      simpa only [List.map_cons, List.map_nil] using
        (List.Nodup.map (f := (Subtype.val : ↥S → V)) Subtype.val_injective nd)
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact layer_away G v triangle (sub a.property)
      · exact layer_away G v triangle (sub b.property)
      · exact layer_away G v triangle (sub c.property)
      · exact layer_away G v triangle (sub d.property)
      · exact layer_away G v triangle (sub e.property)
  let atX : ↥S := ⟨x, hx⟩
  have upper := leaf_degreeIn_le_three G v regular triangle S sub hx
  have deg : F.degree atX = 3 := by
    change (G.induce (S : Set V)).degree atX = 3
    rw [← degreeIn_eq_induced G S atX]
    change degreeIn G S x = 3
    omega
  have two (u : ↥S) : 2 ≤ F.degree u := (minimum u.val u.property).trans
    (degreeIn_eq_induced G S u).le
  exact no_local_degree_three F parent noSquare sep paths deg
    (fun c _ => two c) (fun _ b _ _ => two b)

end

end W141.LeafPaths
