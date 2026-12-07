import W868Draft.CriticalDegreeBounds
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace W868.ThirteenIndependent

open SimpleGraph Finset
open scoped BigOperators

private theorem clique_bound {X : Type*} (G : SimpleGraph X) (free : G.CliqueFree 4)
    (S : Finset X) (complete : G.IsClique (S : Set X)) : S.card ≤ 3 := by
  by_contra big
  obtain ⟨T,inc,card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ S.card)
  exact free T ⟨fun _ hi _ hj ne => complete (inc hi) (inc hj) ne,card⟩

private theorem forbid_four {X : Type*} (G : SimpleGraph X) (free : G.CliqueFree 4)
    (a b c d : X) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let f : Fin 4 → X := ![a,b,c,d]
  have linked (i j : Fin 4) (ne : i≠j) : G.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f, SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g G := ⟨f,fun h => linked _ _ h⟩
  have inj : Function.Injective f := fun i j eq => Classical.byContradiction
    (fun ne => (linked i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free

private theorem far_bound {X : Type*} (G : SimpleGraph X)
    (free : G.CliqueFree 4) (small : Gᶜ.CliqueFree 4) {a b : X} (ab : Gᶜ.Adj a b)
    (S : Finset X) (far : ∀ x ∈ S, Gᶜ.Adj a x ∧ Gᶜ.Adj b x) : S.card ≤ 3 := by
  apply clique_bound G free S
  intro x hx y hy ne
  by_contra notEdge
  have xy : Gᶜ.Adj x y := ⟨ne,notEdge⟩
  exact forbid_four Gᶜ small _ _ _ _ ab (far x hx).1 (far y hy).1 (far x hx).2 (far y hy).2 xy

/-- In a four-clique-free graph on thirteen vertices with at most 28 edges
and minimum degree at least four, an independent four-set always exists. -/
theorem independent_four {X : Type*} [Fintype X] (G : SimpleGraph X)
    (order : Fintype.card X = 13) (free : G.CliqueFree 4)
    (low : ∀ x, 4 ≤ Nat.card (G.neighborSet x)) (cap : Nat.card G.edgeSet ≤ 28) :
    ∃ S : Finset X, S.card=4 ∧ ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y := by
  classical
  have concl (bad : ¬Gᶜ.CliqueFree 4) :
      ∃ S : Finset X, S.card=4 ∧ ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y := by
    obtain ⟨S,hS⟩ := Classical.not_forall.mp bad
    have clique : Gᶜ.IsNClique 4 S := Classical.byContradiction hS
    exact ⟨S,clique.2,fun x hx y hy adj => (clique.1 hx hy adj.ne).2 adj⟩
  apply concl
  intro small
  let : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,_,bound,cost,_,_⟩ := W868.CriticalBlocks.degree_bounds G low cap
  rw [order] at cost
  have dv : (G.neighborFinset v).card=4 := by
    rw [G.card_neighborFinset_eq_degree]
    have e : Nat.card (G.neighborSet v)=G.degree v := by
      rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
    omega
  let A := G.neighborFinset v
  let B := (Finset.univ.erase v) \ A
  have neigh (z : X) : z ∈ A ↔ G.Adj v z := G.mem_neighborFinset _ _
  have inc : A ⊆ Finset.univ.erase v := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨((neigh z).mp hz).ne.symm,Finset.mem_univ _⟩
  have sizeB : B.card=8 := by
    have counts := Finset.card_sdiff_add_card_eq_card inc
    change B.card + A.card = _ at counts
    have erased : (Finset.univ.erase v).card=12 := by simp [Finset.card_erase_of_mem,order]
    change A.card=4 at dv
    omega
  have member (z : X) (hz : z ∈ B) : Gᶜ.Adj v z := by
    obtain ⟨off,non⟩ := Finset.mem_sdiff.mp hz
    exact ⟨(Finset.mem_erase.mp off).1.symm,fun e => non ((neigh z).mpr e)⟩
  have excludes (z : X) (hz : z ∈ A) : z ∉ B := fun here => (Finset.mem_sdiff.mp here).2 hz
  have pair : ∃ x ∈ A, ∃ y ∈ A, Gᶜ.Adj x y := by
    by_contra none
    have cl : G.IsClique (A : Set X) := by
      intro x hx y hy ne
      exact Classical.byContradiction (fun h => none ⟨x,hx,y,hy,ne,h⟩)
    have := clique_bound G free A cl
    change A.card=4 at dv
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := pair
  let T := B.filter fun w => G.Adj x w ∨ G.Adj y w
  have many : 5≤T.card := by
    have few : (B \ T).card ≤ 3 := far_bound G free small xy _ (by
      intro z hz
      obtain ⟨inB,out⟩ := Finset.mem_sdiff.mp hz
      have missing : ¬(G.Adj x z ∨ G.Adj y z) := fun h => out (Finset.mem_filter.mpr ⟨inB,h⟩)
      exact ⟨⟨fun eq => excludes x hx (eq ▸ inB),fun e => missing (Or.inl e)⟩,
        ⟨fun eq => excludes y hy (eq ▸ inB),fun e => missing (Or.inr e)⟩⟩)
    have sum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ B : T ⊆ B)
    change (B \ T).card + T.card = B.card at sum
    omega
  have heavy (w : X) (hw : w ∈ T) : 5 ≤ G.degree w := by
    obtain ⟨inB,touch⟩ := Finset.mem_filter.mp hw
    let D := B.filter (G.Adj w)
    have sub : D ⊆ B.erase w := by
      intro z hz
      obtain ⟨mem,adj⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_erase.mpr ⟨adj.ne.symm,mem⟩
    have few : (B.erase w \ D).card ≤ 3 := far_bound G free small (member w inB) _ (by
      intro z hz
      obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp inside
      exact ⟨member z mem,⟨diff.symm,fun h => out (Finset.mem_filter.mpr ⟨mem,h⟩)⟩⟩)
    have counts := Finset.card_sdiff_add_card_eq_card sub
    have size : (B.erase w).card=7 := by rw [Finset.card_erase_of_mem inB,sizeB]
    have fourD : 4 ≤ D.card := by omega
    have extra : ∃ u, u ∉ B ∧ G.Adj w u := by
      rcases touch with h | h
      · exact ⟨x,excludes x hx,h.symm⟩
      · exact ⟨y,excludes y hy,h.symm⟩
    obtain ⟨u,notB,adj⟩ := extra
    have notD : u ∉ D := fun hu => notB (Finset.mem_filter.mp hu).1
    have incN : insert u D ⊆ G.neighborFinset w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (G.mem_neighborFinset _ _).mpr adj
      · exact (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hz).2
    have hcard := Finset.card_le_card incN
    rw [Finset.card_insert_of_notMem notD,G.card_neighborFinset_eq_degree] at hcard
    omega
  have boundSum : (∑ z, (4 + if z ∈ T then 1 else 0 : Nat)) ≤ ∑ z, G.degree z := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : z ∈ T
    · simpa [hz] using heavy z hz
    · simpa [hz,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree] using low z
  have eval : (∑ z, (4 + if z ∈ T then 1 else 0 : Nat)) = 52 + T.card := by
    simp [Finset.sum_add_distrib,order]
  have edges : G.edgeFinset.card ≤ 28 := by simpa only [Nat.card_eq_fintype_card,G.card_edgeSet] using cap
  rw [eval,G.sum_degrees_eq_twice_card_edges] at boundSum
  omega

end W868.ThirteenIndependent

#print axioms W868.ThirteenIndependent.independent_four
