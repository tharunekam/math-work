import C4IndependentCounting
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sum

/-! Padding a triangle-free C₄-free graph by a disjoint star. -/

namespace Erdos159StarPadding

open SimpleGraph Finset Erdos159Research
open scoped Classical

private abbrev StarVerts (n : ℕ) := Unit ⊕ Fin (n + 1)
private abbrev Star (n : ℕ) : SimpleGraph (StarVerts n) :=
  completeBipartiteGraph Unit (Fin (n + 1))

private theorem sum_unique {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : CommonNeighborUnique G) (hH : CommonNeighborUnique H) :
    CommonNeighborUnique (G ⊕g H) := by
  rintro (a | a) (c | c) (b | b) (d | d)
  all_goals simp [SimpleGraph.sum]
  all_goals first
    | exact fun hac hab hcb had hcd => hG hac hab hcb had hcd
    | exact fun hac hab hcb had hcd => hH hac hab hcb had hcd

private theorem star_unique (n : ℕ) : CommonNeighborUnique (Star n) := by
  rintro (⟨⟩ | a) (⟨⟩ | c) (⟨⟩ | b) (⟨⟩ | d) <;> simp [Star, completeBipartiteGraph]

private def NoTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → False

private theorem noTriangle_of_free {V : Type} {G : SimpleGraph V}
    (h : G.CliqueFree 3) : NoTriangle G := by
  classical
  intro a b c hab hac hbc
  exact h {a,b,c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)

private theorem free_of_noTriangle {V : Type} {G : SimpleGraph V}
    (h : NoTriangle G) : G.CliqueFree 3 := by
  classical
  intro S hS
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact h a b c hab hac hbc

private theorem sum_noTriangle {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : NoTriangle G) (hH : NoTriangle H) : NoTriangle (G ⊕g H) := by
  rintro (a | a) (b | b) (c | c)
  all_goals simp [SimpleGraph.sum]
  all_goals first | exact hG a b c | exact hH a b c

private theorem star_noTriangle (n : ℕ) : NoTriangle (Star n) := by
  rintro (⟨⟩ | a) (⟨⟩ | b) (⟨⟩ | c) <;> simp [Star, completeBipartiteGraph]

private theorem independent_card_lt {V : Type} {G : SimpleGraph V} {n : ℕ}
    (hcomp : ¬ (completeGraph (Fin n)).IsContained Gᶜ)
    {S : Finset V} (hS : G.IsIndepSet S) : S.card < n := by
  classical
  by_contra! h
  obtain ⟨T,hTS,hTcard⟩ := Finset.exists_subset_card_eq h
  have hI : G.IsIndepSet T := fun _ ha _ hb hab => hS (hTS ha) (hTS hb) hab
  apply hcomp
  apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
  intro hfree
  exact hfree T ((SimpleGraph.isNClique_compl (G := G)).mpr ⟨hI, hTcard⟩)

private theorem pad_independent_card {V : Type} (G : SimpleGraph V) (n : ℕ)
    (hcomp : ¬ (completeGraph (Fin n)).IsContained Gᶜ)
    (S : Finset (V ⊕ StarVerts n)) (hS : (G ⊕g Star n).IsIndepSet S) :
    S.card ≤ 2*n := by
  classical
  have hleft : G.IsIndepSet S.toLeft := by
    intro a ha b hb hab hedge
    exact hS (Finset.mem_toLeft.mp ha) (Finset.mem_toLeft.mp hb)
      (fun heq => hab (Sum.inl.inj heq)) (SimpleGraph.sum_adj_inl.mpr hedge)
  have hL := independent_card_lt hcomp hleft
  let c : StarVerts n := Sum.inl ()
  let l : StarVerts n := Sum.inr 0
  have hR : S.toRight.card < Fintype.card (StarVerts n) := by
    by_cases hc : c ∈ S.toRight
    · have hl : l ∉ S.toRight := by
        intro hl
        apply hS (Finset.mem_toRight.mp hc) (Finset.mem_toRight.mp hl)
          (by simp [c,l])
        exact SimpleGraph.sum_adj_inr.mpr (by simp [c,l,Star,completeBipartiteGraph])
      exact Finset.card_lt_univ_of_notMem hl
    · exact Finset.card_lt_univ_of_notMem hc
  have hR' : S.toRight.card < 1 + (n+1) := by simpa [StarVerts] using hR
  have hparts := S.card_toLeft_add_card_toRight
  omega

private theorem pad_no_large_complement {V : Type} (G : SimpleGraph V) (n : ℕ)
    (hcomp : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    ¬ (completeGraph (Fin (2*n+1))).IsContained (G ⊕g Star n)ᶜ := by
  have hfree : (G ⊕g Star n).IndepSetFree (2*n+1) := by
    intro S hS
    have hbound := pad_independent_card G n hcomp S hS.isIndepSet
    have heq := hS.card_eq
    omega
  exact fun h => h.not_cliqueFree ((SimpleGraph.cliqueFree_compl (G := G ⊕g Star n)).mpr hfree)

/-- Adjoin a star with n+1 leaves and relabel its disjoint union with G by Fin M.
The resulting threshold is 2n+1 and the center has more than half that many neighbors. -/
theorem exists_high_degree_padding (n m : ℕ) (G : SimpleGraph (Fin m))
    (_hn : 1 ≤ n) (hC4 : ¬ (cycleGraph 4).IsContained G) (htri : G.CliqueFree 3)
    (hcomp : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    ∃ M : ℕ, m ≤ M ∧ ∃ H : SimpleGraph (Fin M),
      ¬ (cycleGraph 4).IsContained H ∧ H.CliqueFree 3 ∧
      ¬ (completeGraph (Fin (2*n+1))).IsContained Hᶜ ∧
      ∃ x : Fin M, 2*n+1 < 2*(Finset.univ.filter (H.Adj x)).card := by
  classical
  let X := Fin m ⊕ StarVerts n
  let P : SimpleGraph X := G ⊕g Star n
  let M := Fintype.card X
  let e : Fin M ≃ X := (Fintype.equivFin X).symm
  let H : SimpleGraph (Fin M) := P.comap e
  let iso : H ≃g P := SimpleGraph.Iso.comap e P
  have hM : m ≤ M := by simp [M,X,StarVerts]
  have hcP : ¬ (cycleGraph 4).IsContained P :=
    (not_cycleFour_contained_iff P).mpr
      (sum_unique ((not_cycleFour_contained_iff G).mp hC4) (star_unique n))
  have htP : P.CliqueFree 3 :=
    free_of_noTriangle (sum_noTriangle (noTriangle_of_free htri) (star_noTriangle n))
  have hiP := pad_no_large_complement G n hcomp
  refine ⟨M,hM,H,fun h => hcP (h.trans iso.isContained),?_,?_,?_⟩
  · by_contra h
    exact (((H.not_cliqueFree_iff_top_isContained 3).mp h).trans iso.isContained).not_cliqueFree htP
  · intro h
    have f : Hᶜ ↪g Pᶜ := SimpleGraph.Embedding.complEquiv iso.toEmbedding
    exact hiP (h.trans f.isContained)
  · let center : X := Sum.inr (Sum.inl ())
    let leaf : Fin (n+1) → Fin M := fun i => e.symm (Sum.inr (Sum.inr i))
    have hinj : Function.Injective leaf := by
      intro i j hij
      exact Sum.inr.inj (Sum.inr.inj (e.symm.injective hij))
    refine ⟨e.symm center, ?_⟩
    apply lt_of_lt_of_le (show 2*n+1 < 2*(n+1) by omega)
    apply Nat.mul_le_mul_left
    calc
      n+1 = (Finset.univ.image leaf).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card (by
        intro x hx
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        change P.Adj (e (e.symm center)) (e (e.symm (Sum.inr (Sum.inr i))))
        simp [P,center,SimpleGraph.sum,Star,completeBipartiteGraph])

end Erdos159StarPadding
