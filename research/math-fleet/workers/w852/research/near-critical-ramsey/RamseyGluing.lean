import Support
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

namespace RamseyGluing
open SimpleGraph

variable {V W : Type*}

/-- Keep both induced graphs, join all new vertices to A, and join none to its complement. -/
def glue (G : SimpleGraph V) (H : SimpleGraph W) (A : Set V) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr x, .inr y => H.Adj x y
    | .inl x, .inr _ => x ∈ A
    | .inr _, .inl x => x ∈ A
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => H.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless := ⟨by
    intro x
    cases x with
    | inl v => exact G.loopless.irrefl v
    | inr w => exact H.loopless.irrefl w⟩

theorem compl_glue (G : SimpleGraph V) (H : SimpleGraph W) (A : Set V) :
    (glue G H A)ᶜ = glue Gᶜ Hᶜ Aᶜ := by
  classical
  ext x y
  cases x <;> cases y <;> simp [glue, SimpleGraph.compl_adj]

private theorem clique_card_lt {G : SimpleGraph V} {n : Nat} (free : G.CliqueFree n)
    {T : Finset V} (cl : G.IsClique (T : Set V)) : T.card < n := by
  apply Nat.lt_of_not_ge
  intro h
  exact (SimpleGraph.CliqueFree.mono h free) T ⟨cl, rfl⟩

/-- A mixed clique consists of two cliques, with its old vertices in A whenever
the new part is nonempty. The same statement for independent sets follows by complementation. -/
theorem glue_isClique_iff (G : SimpleGraph V) (H : SimpleGraph W) (A : Set V)
    (T : Finset (V ⊕ W)) :
    (glue G H A).IsClique (T : Set (V ⊕ W)) ↔
      G.IsClique (T.toLeft : Set V) ∧ H.IsClique (T.toRight : Set W) ∧
      (T.toRight.Nonempty → (T.toLeft : Set V) ⊆ A) := by
  constructor
  · intro cl
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy ne
      exact cl (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
        (fun e => ne (Sum.inl.inj e))
    · intro x hx y hy ne
      exact cl (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)
        (fun e => ne (Sum.inr.inj e))
    · rintro ⟨w, hw⟩ x hx
      exact cl (Finset.mem_toLeft.mp hx) (Finset.mem_toRight.mp hw)
        (by intro h; cases h)
  · rintro ⟨left, right, inside⟩ (x | x) hx (y | y) hy ne
    · exact left (Finset.mem_toLeft.mpr hx) (Finset.mem_toLeft.mpr hy)
        (fun e => ne (congrArg Sum.inl e))
    · exact inside ⟨y, Finset.mem_toRight.mpr hy⟩ (Finset.mem_toLeft.mpr hx)
    · exact inside ⟨x, Finset.mem_toRight.mpr hx⟩ (Finset.mem_toLeft.mpr hy)
    · exact right (Finset.mem_toRight.mpr hx) (Finset.mem_toRight.mpr hy)
        (fun e => ne (congrArg Sum.inr e))

/-- The added graph may use every unit of the clique budget left by the largest clique in A. -/
theorem glue_cliqueFree (G : SimpleGraph V) (H : SimpleGraph W) (A : Set V)
    (s a : Nat) (old : G.CliqueFree s) (new : H.CliqueFree (s-a))
    (cap : ∀ T : Finset V, (T : Set V) ⊆ A → G.IsClique (T : Set V) → T.card ≤ a) :
    (glue G H A).CliqueFree s := by
  classical
  intro T ht
  obtain ⟨left, right, inside⟩ := (glue_isClique_iff G H A T).mp ht.isClique
  have total : T.toLeft.card + T.toRight.card = T.card :=
    Finset.card_toLeft_add_card_toRight
  have size := ht.card_eq
  by_cases empty : T.toRight = ∅
  · have hlt := clique_card_lt old left
    have hz : T.toRight.card = 0 := by simp [empty]
    omega
  · have bound := cap T.toLeft (inside (Finset.nonempty_iff_ne_empty.mpr empty)) left
    have added := clique_card_lt new right
    omega

/-- An avoiding graph on a finite vertex type has order strictly below the registered number. -/
private theorem avoider_lt [Fintype V] (G : SimpleGraph V) (s t : Nat)
    (red : G.CliqueFree s) (blue : Gᶜ.CliqueFree t) :
    Fintype.card V < classicalRamsey s t := by
  apply Nat.lt_of_not_ge
  intro hg
  rcases Erdos77Bounds.classicalRamsey_property_of_card s t hg G with h | h
  · exact ((SimpleGraph.not_cliqueFree_iff_top_isContained s).mpr h) red
  · exact ((SimpleGraph.not_cliqueFree_iff_top_isContained t).mpr h) blue

/-- Quantitative distance from the registered Ramsey threshold, for any split of any avoiding graph.
Here a bounds cliques on A, and b bounds independent sets on its complement. -/
theorem order_add_residual_ramsey_le [Fintype V] (G : SimpleGraph V) (A : Set V)
    (s t a b : Nat) (red : G.CliqueFree s) (blue : Gᶜ.CliqueFree t)
    (redCap : ∀ T : Finset V, (T : Set V) ⊆ A → G.IsClique (T : Set V) → T.card ≤ a)
    (blueCap : ∀ T : Finset V, (T : Set V) ⊆ Aᶜ → Gᶜ.IsClique (T : Set V) → T.card ≤ b) :
    Fintype.card V + classicalRamsey (s-a) (t-b) ≤ classicalRamsey s t := by
  classical
  let m := classicalRamsey (s-a) (t-b)
  change Fintype.card V + m ≤ classicalRamsey s t
  by_cases zero : m = 0
  · simpa only [zero, Nat.add_zero] using (avoider_lt G s t red blue).le
  have smaller : m-1 < m := by omega
  obtain ⟨H, hr, hb⟩ := Erdos77Bounds.exists_ramseyFree_of_lt
    (n := m-1) (k := s-a) (l := t-b) smaller
  have gr := glue_cliqueFree G H A s a red hr redCap
  have gb : (glue G H A)ᶜ.CliqueFree t := by
    rw [compl_glue]
    exact glue_cliqueFree Gᶜ Hᶜ Aᶜ t b blue hb blueCap
  have h := avoider_lt (glue G H A) s t gr gb
  have card : Fintype.card V + (m-1) < classicalRamsey s t := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using h
  omega

#print axioms glue_isClique_iff
#print axioms glue_cliqueFree
#print axioms order_add_residual_ramsey_le
end RamseyGluing
