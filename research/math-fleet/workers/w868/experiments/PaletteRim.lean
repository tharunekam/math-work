import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

namespace W868

open SimpleGraph

/-- A finite triangle-free edge-labelled graph blocking every spoke assignment
with values strictly below k. The edge labels themselves are also below k. -/
structure PaletteRim (k : ℕ) where
  V : Type
  finite : Fintype V
  graph : SimpleGraph V
  triangleFree : graph.CliqueFree 3
  label : V → V → ℕ
  label_symm : ∀ x y, label x y = label y x
  label_lt : ∀ x y, graph.Adj x y → label x y < k
  blocks : ∀ d : V → ℕ, (∀ x, d x < k) →
    ∃ x y, graph.Adj x y ∧ d x = label x y ∧ d y = label x y

private theorem noTriangle {V : Type} {G : SimpleGraph V} (h : G.CliqueFree 3)
    {u v w : V} (uv : G.Adj u v) (uw : G.Adj u w) (vw : G.Adj v w) : False := by
  classical
  exact h {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv, uw, vw⟩)

private theorem freeBox {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}
    (hH : H.CliqueFree 3) (hG : G.CliqueFree 3) : (H.boxProd G).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases x with ⟨a, i⟩
  rcases y with ⟨b, j⟩
  rcases z with ⟨c, l⟩
  change (H.Adj a b ∧ i = j) ∨ (G.Adj i j ∧ a = b) at xy
  change (H.Adj a c ∧ i = l) ∨ (G.Adj i l ∧ a = c) at xz
  change (H.Adj b c ∧ j = l) ∨ (G.Adj j l ∧ b = c) at yz
  rcases xy with ⟨hab, rfl⟩ | ⟨hij, rfl⟩ <;>
    rcases xz with ⟨hac, rfl⟩ | ⟨hil, rfl⟩ <;>
    rcases yz with ⟨hbc, e⟩ | ⟨hjl, e⟩ <;>
    first
    | exact noTriangle hH hab hac hbc
    | exact noTriangle hG hij hil hjl
    | subst_vars; simp_all

private def emptyRim : PaletteRim 0 where
  V := Unit
  finite := inferInstance
  graph := ⊥
  triangleFree := SimpleGraph.cliqueFree_bot (by decide)
  label := fun _ _ => 0
  label_symm := fun _ _ => rfl
  label_lt := by simp
  blocks := fun d h => (Nat.not_lt_zero (d ()) (h ())).elim

/-- A graph requiring more vertex colours than there are vertices in the
previous rim is sufficient. Each row in the box chooses only one coordinate. -/
noncomputable def PaletteRim.next {k : ℕ} (R : PaletteRim k) {U : Type}
    [Fintype U] (H : SimpleGraph U) (hfree : H.CliqueFree 3)
    (hchrom : ¬ H.Colorable (@Fintype.card R.V R.finite)) : PaletteRim (k+1) := by
  classical
  letI : Fintype R.V := R.finite
  let C (p q : U × R.V) := if p.1 = q.1 then R.label p.2 q.2 else k
  refine ⟨U × R.V, inferInstance, H.boxProd R.graph, freeBox hfree R.triangleFree,
    C, ?_, ?_, ?_⟩
  · intro p q
    by_cases eq : p.1 = q.1
    · simp only [C, if_pos eq, if_pos eq.symm, R.label_symm p.2 q.2]
    · simp only [C, if_neg eq, if_neg (Ne.symm eq)]
  · intro p q edge
    rcases edge with ⟨hu, _⟩ | ⟨hv, eq⟩
    · simp [C, hu.ne]
    · simpa only [C, if_pos eq] using Nat.lt_succ_of_lt (R.label_lt _ _ hv)
  · intro d hb
    by_contra h
    have occurs (u : U) : ∃ x : R.V, d (u, x) = k := by
      by_contra hmissing
      have smaller (x : R.V) : d (u, x) < k := by
        have hne : d (u, x) ≠ k := fun e => hmissing ⟨x, e⟩
        have := hb (u, x)
        omega
      obtain ⟨x, y, e, ex, ey⟩ := R.blocks (fun x => d (u, x)) smaller
      apply h
      exact ⟨(u, x), (u, y), Or.inr ⟨e, rfl⟩, by simpa [C] using ex,
        by simpa [C] using ey⟩
    choose coord picked using occurs
    apply hchrom
    refine ⟨SimpleGraph.Coloring.mk (fun u => (Fintype.equivFin R.V) (coord u)) ?_⟩
    intro u v uv equal
    have same : coord u = coord v := (Fintype.equivFin R.V).injective equal
    apply h
    exact ⟨(u, coord u), (v, coord u), Or.inl ⟨uv, rfl⟩,
      by simpa [C, uv.ne] using picked u,
      by simpa [C, uv.ne, same] using picked v⟩

/-- Given the finite high-chromatic triangle-free theorem, the explicit
induction supplies an obstruction for every finite initial palette. -/
theorem finite_palette_obstructions
    (host : ∀ t : ℕ, ∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U),
      H.CliqueFree 3 ∧ ¬ H.Colorable t) :
    ∀ k : ℕ, Nonempty (PaletteRim k) := by
  intro k
  induction k with
  | zero => exact ⟨emptyRim⟩
  | succ k ih =>
    obtain ⟨R⟩ := ih
    obtain ⟨U, hU, H, hf, hc⟩ := host (@Fintype.card R.V R.finite)
    letI : Fintype U := hU
    exact ⟨R.next H hf hc⟩

end W868

#print axioms W868.finite_palette_obstructions
