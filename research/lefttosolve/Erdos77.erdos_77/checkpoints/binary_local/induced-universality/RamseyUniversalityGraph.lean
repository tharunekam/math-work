import RamseyUniversalityDyadicPacking
import RamseyUniversalityGrowing
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Erdos77Universality

open SimpleGraph

private noncomputable def shade {V : Type} (G : SimpleGraph V) (x y : V) : Bool :=
  @decide (G.Adj x y) (Classical.propDecidable _)

private theorem shade_symm {V : Type} (G : SimpleGraph V) (x y : V) :
    shade G x y=shade G y x := decide_eq_decide.mpr (G.adj_comm x y)

private theorem clique_cap {V : Type} (G : SimpleGraph V) (k : ℕ)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (S : List V) :
    ∀ c L, Mono (shade G) c S L → L.length≤k := by
  classical
  intro c L mono
  by_contra! big
  have color {x y : V} (hx : x∈L) (hy : y∈L) (ne : x≠y) :=
    mono_all_edges (shade_symm G) mono hx hy ne
  have card := List.toFinset_card_of_nodup mono.distinct
  cases c with
  | false =>
    apply (SimpleGraph.CliqueFree.mono (Nat.le_of_lt big) blue) L.toFinset
    refine ⟨?_,card⟩
    intro x hx y hy ne
    exact ⟨ne,of_decide_eq_false (color (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) ne)⟩
  | true =>
    apply (SimpleGraph.CliqueFree.mono (Nat.le_of_lt big) red) L.toFinset
    refine ⟨?_,card⟩
    intro x hx y hy ne
    exact of_decide_eq_true (color (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) ne)

/-- Every prescribed 17-vertex simple graph embeds as an induced subgraph,
with pairwise-disjoint vertex images across all prescribed templates. -/
theorem graph_seventeen_packing (N k : ℕ) (hk : 16384≤k)
    (G : SimpleGraph (Fin N)) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (large : 2^((k-2)/2)≤N) (H : Fin ((N+33)/34) → SimpleGraph (Fin 17)) :
    ∃ f : (j : Fin ((N+33)/34)) → H j ↪g G,
      ∀ j l, j≠l → ∀ u v, f j u≠f l v := by
  classical
  let S := (Finset.univ : Finset (Fin N)).toList
  have len : S.length=N := by simp [S,Finset.length_toList]
  have ht : 2^((k-2)/2)≤S.length := by simpa only [len] using large
  have p := half_order_packing (shade G) k hk S Finset.univ.nodup_toList
    (clique_cap G k red blue S) ht
  rw [len] at p
  obtain ⟨e,_,inj,dis,pairs⟩ := p (fun j i l => shade (H j) i l)
  have adj (j : Fin ((N+33)/34)) (i l : Fin 17) :
      G.Adj (e j i) (e j l) ↔ (H j).Adj i l := by
    rcases lt_trichotomy i.val l.val with lt|eq|gt
    · exact decide_eq_decide.mp (pairs j i l lt)
    · have eq' := Fin.ext eq
      subst l
      simp
    · exact (G.adj_comm _ _).trans ((decide_eq_decide.mp (pairs j l i gt)).trans ((H j).adj_comm _ _))
  let f (j : Fin ((N+33)/34)) : H j ↪g G :=
    { toFun := e j
      inj' := fun {i l} eq => Classical.byContradiction (fun ne => inj j i l ne eq)
      map_rel_iff' := adj j _ _ }
  exact ⟨f,dis⟩

end Erdos77Universality
#print axioms Erdos77Universality.graph_seventeen_packing
