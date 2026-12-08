import W868Draft.SquareListExtension
import W868Draft.FourCycleAtFourteen
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fin.VecNotation

/-! # Four-colour extension across a low-degree four-cycle -/

namespace W868.CriticalBlocks
open SimpleGraph Finset W868.SquareListExtension
variable {V : Type*} [Fintype V]

private noncomputable def available (G : SimpleGraph V) (U : Finset V) (c : V → Fin 4) (x : V) : Finset (Fin 4) := by
  classical
  exact (((G.neighborFinset x) \ U).image c)ᶜ

private theorem enough_colours (G : SimpleGraph V) (U : Finset V) (c : V → Fin 4)
    (x : V) (cap : Nat.card (G.neighborSet x) ≤ 4) (S : Finset V)
    (inside : S ⊆ U) (neighbors : ∀ y ∈ S, G.Adj x y) : S.card ≤ (available G U c x).card := by
  classical
  let N := G.neighborFinset x
  have hn : N.card ≤ 4 := by
    simpa only [N, G.card_neighborFinset_eq_degree, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] using cap
  have hs : S ⊆ U ∩ N := by
    intro y hy
    exact Finset.mem_inter.mpr ⟨inside hy, (G.mem_neighborFinset _ _).mpr (neighbors y hy)⟩
  have bound := Finset.card_le_card hs
  have sub : (U ∩ N).card ≤ N.card := Finset.card_le_card Finset.inter_subset_right
  have diff := Finset.card_sdiff (s := U) (t := N)
  have imageBound : ((N \ U).image c).card ≤ (N \ U).card := Finset.card_image_le
  change S.card ≤ (((N \ U).image c)ᶜ).card
  rw [Finset.card_compl, Fintype.card_fin]
  omega

private theorem glue_square (G : SimpleGraph V) (t : Fin 4 ↪ V) (c : V → Fin 4) (p : Fin 4 → Fin 4)
    (off : ∀ x y, x ≠ t 0 → y ≠ t 0 → G.Adj x y → c x ≠ c y)
    (pal : ∀ i, p i ∈ available G (Finset.univ.map t) c (t i))
    (valid : ∀ i j, G.Adj (t i) (t j) → p i ≠ p j) : G.Colorable 4 := by
  classical
  let U : Finset V := Finset.univ.map t
  have mem (i : Fin 4) : t i ∈ U := Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have index {x : V} (h : x ∈ U) : ∃ i, t i = x := by
    obtain ⟨i, _, e⟩ := Finset.mem_map.mp h
    exact ⟨i,e⟩
  let d (x : V) : Fin 4 := if h : x ∈ U then p (Classical.choose (index h)) else c x
  have assigned (i) : d (t i) = p i := by
    change (if h : t i ∈ U then p (Classical.choose (index h)) else c (t i)) = p i
    rw [dif_pos (mem i)]
    exact congrArg p (t.injective (Classical.choose_spec (index (mem i))))
  have cross (i) {y : V} (hy : y ∉ U) (edge : G.Adj (t i) y) : p i ≠ c y := by
    intro eq
    have h := pal i
    change p i ∈ (((G.neighborFinset (t i) \ U).image c)ᶜ) at h
    exact (Finset.mem_compl.mp h) (Finset.mem_image.mpr ⟨y,
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,hy⟩,eq.symm⟩)
  refine ⟨SimpleGraph.Coloring.mk d ?_⟩
  intro x y edge
  by_cases hx : x ∈ U
  · obtain ⟨i,rfl⟩ := index hx
    by_cases hy : y ∈ U
    · obtain ⟨j,rfl⟩ := index hy
      simpa only [assigned] using valid i j edge
    · rw [assigned, show d y = c y by simp [d,hy]]
      exact cross i hy edge
  · by_cases hy : y ∈ U
    · obtain ⟨j,rfl⟩ := index hy
      rw [assigned, show d x = c x by simp [d,hx]]
      exact (cross j hx edge.symm).symm
    · rw [show d x = c x by simp [d,hx], show d y = c y by simp [d,hy]]
      exact off x y (fun e => hx (e.symm ▸ mem 0)) (fun e => hy (e.symm ▸ mem 0)) edge

private theorem paint_square (G : SimpleGraph V) (t : Fin 4 ↪ V)
    (cap : ∀ i : Fin 4, Nat.card (G.neighborSet (t i)) ≤ 4) (e01 : G.Adj (t 0) (t 1))
    (e12 : G.Adj (t 1) (t 2)) (e23 : G.Adj (t 2) (t 3)) (e30 : G.Adj (t 3) (t 0))
    (miss : ¬ G.Adj (t 1) (t 3)) (c : V → Fin 4)
    (off : ∀ x y, x ≠ t 0 → y ≠ t 0 → G.Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  let U : Finset V := Finset.univ.map t
  let L (i : Fin 4) (z : Fin 4) := z ∈ available G U c (t i)
  have mem (i : Fin 4) : t i ∈ U := Finset.mem_map.mpr ⟨i, Finset.mem_univ i,rfl⟩
  have two (i j k : Fin 4) (jk : j ≠ k) (a : G.Adj (t i) (t j)) (b : G.Adj (t i) (t k)) : HasTwo (L i) := by
    have vjk := (show t j ≠ t k from fun e => jk (t.injective e))
    apply Finset.one_lt_card_iff.mp
    have h := enough_colours G U c (t i) (cap i) {t j,t k}
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl <;> exact mem _) (by
        intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact a
        · exact b)
    rw [Finset.card_pair vjk] at h
    omega
  have three (i j k m : Fin 4) (jk : j ≠ k) (jm : j ≠ m) (km : k ≠ m)
      (a : G.Adj (t i) (t j)) (b : G.Adj (t i) (t k)) (d : G.Adj (t i) (t m)) : HasThree (L i) := by
    have vjk : t j ≠ t k := fun e => jk (t.injective e)
    have vjm : t j ≠ t m := fun e => jm (t.injective e)
    have vkm : t k ≠ t m := fun e => km (t.injective e)
    apply Finset.two_lt_card_iff.mp
    have h := enough_colours G U c (t i) (cap i) {t j,t k,t m}
      (by intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact mem _) (by
        intro y hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact a
        · exact b
        · exact d)
    have sz : ({t j,t k,t m} : Finset V).card = 3 := by simp [vjk,vjm,vkm]
    rw [sz] at h
    omega
  have b2 := two 1 0 2 (by decide) e01.symm e12
  have d2 := two 3 2 0 (by decide) e23.symm e30
  have squares : ∃ s : Square (L 0) (L 1) (L 2) (L 3), G.Adj (t 0) (t 2) → s.a ≠ s.c := by
    by_cases diag : G.Adj (t 0) (t 2)
    · obtain ⟨s, ac⟩ := colour_diamond
        (three 0 1 2 3 (by decide) (by decide) (by decide) e01 diag e30.symm) b2
        (three 2 0 1 3 (by decide) (by decide) (by decide) diag.symm e12.symm e23) d2
      exact ⟨s,fun _ => ac⟩
    · obtain ⟨s⟩ := colour_square (two 0 1 3 (by decide) e01 e30.symm) b2
        (two 2 1 3 (by decide) e12.symm e23) d2
      exact ⟨s,fun e => (diag e).elim⟩
  obtain ⟨s,ac⟩ := squares
  let p : Fin 4 → Fin 4 := ![s.a,s.b,s.c,s.d]
  apply glue_square G t c p off
  · intro i
    fin_cases i <;> first | exact s.inA | exact s.inB | exact s.inC | exact s.inD
  · intro i j e
    fin_cases i <;> fin_cases j <;>
      first | exact (e.ne rfl).elim | exact s.ab | exact s.ab.symm | exact s.bc | exact s.bc.symm
            | exact s.cd | exact s.cd.symm | exact s.da | exact s.da.symm | exact ac e
            | exact (ac e.symm).symm | exact (miss e).elim | exact (miss e.symm).elim

private def embedFour (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : Fin 4 ↪ V := by
  refine ⟨![a,b,c,d],?_⟩
  intro i j e
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (ab e).elim | exact (ac e).elim | exact (ad e).elim | exact (bc e).elim
          | exact (bd e).elim | exact (cd e).elim | exact (ab e.symm).elim | exact (ac e.symm).elim
          | exact (ad e.symm).elim | exact (bc e.symm).elim | exact (bd e.symm).elim | exact (cd e.symm).elim

omit [Fintype V] in
private theorem missing_diagonal (G : SimpleGraph V) (free : G.CliqueFree 4) (t : Fin 4 ↪ V)
    (ab : G.Adj (t 0) (t 1)) (bc : G.Adj (t 1) (t 2)) (cd : G.Adj (t 2) (t 3))
    (da : G.Adj (t 3) (t 0)) (bd : G.Adj (t 1) (t 3)) : ¬ G.Adj (t 0) (t 2) := by
  classical
  intro ac
  apply free (Finset.univ.map t)
  refine ⟨?_, by simp⟩
  intro x hx y hy diff
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  fin_cases i <;> fin_cases j <;>
    first | exact (diff rfl).elim | exact ab | exact bc | exact cd | exact da | exact ac | exact bd
          | exact ab.symm | exact bc.symm | exact cd.symm | exact da.symm | exact ac.symm | exact bd.symm

/-- A four-cycle of low-degree vertices can be colored after its complement.
Consequently each four-cycle in a vertex-critical five-chromatic graph without
a four-clique must contain a vertex of degree at least five. -/
theorem colour_of_low_degree_four_cycle (G : SimpleGraph V) (free : G.CliqueFree 4)
    (t : Fin 4 ↪ V) (a : G.Adj (t 0) (t 1)) (b : G.Adj (t 1) (t 2))
    (c : G.Adj (t 2) (t 3)) (d : G.Adj (t 3) (t 0))
    (cap : ∀ i : Fin 4, Nat.card (G.neighborSet (t i)) ≤ 4)
    (deleted : ∀ v : V, ∃ f : V → Fin 4,
      ∀ x y, x ≠ v → y ≠ v → G.Adj x y → f x ≠ f y) : G.Colorable 4 := by
  classical
  by_cases diagonal : G.Adj (t 1) (t 3)
  · have missing := missing_diagonal G free t a b c d diagonal
    let q := embedFour (t 1) (t 2) (t 3) (t 0)
      (t.injective.ne (by decide)) (t.injective.ne (by decide)) (t.injective.ne (by decide))
      (t.injective.ne (by decide)) (t.injective.ne (by decide)) (t.injective.ne (by decide))
    have qcap (i : Fin 4) : Nat.card (G.neighborSet (q i)) ≤ 4 := by
      fin_cases i <;> first | exact cap 0 | exact cap 1 | exact cap 2 | exact cap 3
    obtain ⟨f,off⟩ := deleted (t 1)
    exact paint_square G q qcap b c d a (fun e => missing e.symm) f off
  · obtain ⟨f,off⟩ := deleted (t 0)
    exact paint_square G t cap a b c d diagonal f off

/-- No vertex-critical non-four-colourable four-clique-free graph of order fourteen can be four-regular. -/
theorem four_colour_at_fourteen (G : SimpleGraph V) (n14 : Fintype.card V = 14)
    (regular : ∀ x, Nat.card (G.neighborSet x) = 4) (free : G.CliqueFree 4)
    (deleted : ∀ v : V, ∃ c : V → Fin 4, ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  obtain ⟨a,b,x,y,ab,xy,ax,bx,ay,by'⟩ := four_cycle_at_fourteen G n14 regular
  let t := embedFour a x b y ax.ne ab ay.ne bx.ne.symm xy by'.ne
  exact colour_of_low_degree_four_cycle G free t ax bx.symm by' ay.symm
    (fun i => (regular (t i)).le) deleted


end W868.CriticalBlocks
#print axioms W868.CriticalBlocks.four_colour_at_fourteen

#print axioms W868.CriticalBlocks.colour_of_low_degree_four_cycle
