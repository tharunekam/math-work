import Support
import Mathlib.Tactic.Ring

/-!
Uncompiled development draft for the vertex-pattern replacement and
collision calculation. Compile against the frozen pins before reuse.
This does not prove the parent Erdős 77 statement.
-/

namespace Erdos77VertexPattern

open Erdos77Deletion

/-- The old vertex selects one color for all its edges to the new block. -/
def rowSplice {U W : Type*} (G : SimpleGraph U) (H : SimpleGraph W)
    (P : U → Prop) : SimpleGraph (U ⊕ W) where
  Adj := fun x y => match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => H.Adj u v
    | Sum.inl u, Sum.inr _ => P u
    | Sum.inr _, Sum.inl u => P u
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro x
    cases x with
    | inl u => exact G.loopless.irrefl u
    | inr w => exact H.loopless.irrefl w⟩

theorem compl_rowSplice {U W : Type*} (G : SimpleGraph U)
    (H : SimpleGraph W) (P : U → Prop) :
    (rowSplice G H P)ᶜ = rowSplice Gᶜ Hᶜ (fun u => ¬ P u) := by
  ext x y
  cases x <;> cases y <;> simp [rowSplice, SimpleGraph.compl_adj]

/-- A finite clique decomposes into its old and new vertices. If it meets
the new block, every old vertex satisfies the cross-edge predicate. -/
theorem rowSplice_cliqueFree_of_caps {U W : Type*} [Fintype U] [Fintype W]
    (G : SimpleGraph U) (H : SimpleGraph W) (P : U → Prop)
    (k a b : ℕ)
    (hG : ∀ S : Finset U, G.IsClique (S : Set U) → S.card ≤ k)
    (hGP : ∀ S : Finset U, G.IsClique (S : Set U) →
      (∀ u ∈ S, P u) → S.card ≤ a)
    (hH : ∀ T : Finset W, H.IsClique (T : Set W) → T.card ≤ b)
    (hab : a + b ≤ k) :
    (rowSplice G H P).CliqueFree (k + 1) := by
  classical
  intro S hS
  let L : Finset U := Finset.univ.filter (fun u => Sum.inl u ∈ S)
  let T : Finset W := Finset.univ.filter (fun w => Sum.inr w ∈ S)
  let il : U ↪ U ⊕ W := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  let ir : W ↪ U ⊕ W := ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩
  have hL (u : U) : u ∈ L ↔ Sum.inl u ∈ S := by simp [L]
  have hT (w : W) : w ∈ T ↔ Sum.inr w ∈ S := by simp [T]
  have hsplit : L.map il ∪ T.map ir = S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        exact (hL u).mp hu
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
        exact (hT w).mp hw
    · intro hx
      cases x with
      | inl u =>
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u, (hL u).mpr hx, rfl⟩)
      | inr w =>
        exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨w, (hT w).mpr hx, rfl⟩)
  have hd : Disjoint (L.map il) (T.map ir) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hy
    change Sum.inr w = Sum.inl u at hw
    cases hw
  have hcard : L.card + T.card = k + 1 := by
    calc
      L.card + T.card = (L.map il ∪ T.map ir).card := by
        rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map]
      _ = k + 1 := hsplit ▸ hS.card_eq
  have hlc : G.IsClique (L : Set U) := by
    intro u hu v hv huv
    exact hS.isClique ((hL u).mp hu) ((hL v).mp hv) (fun h => huv (Sum.inl.inj h))
  have htc : H.IsClique (T : Set W) := by
    intro u hu v hv huv
    exact hS.isClique ((hT u).mp hu) ((hT v).mp hv) (fun h => huv (Sum.inr.inj h))
  by_cases hz : T.card = 0
  · have h := hG L hlc
    omega
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    have hp : ∀ u ∈ L, P u := by
      intro u hu
      exact hS.isClique ((hL u).mp hu) ((hT w).mp hw) (by simp)
    have h₁ := hGP L hlc hp
    have h₂ := hH T htc
    omega

/-- Use the exact already-checked deletion lemma once in each color.
The bound hypothesis is the geometric splice gate (equation (1)
of VertexPatternReplacement.md), to be discharged by the cap lemma. -/
theorem partition_census_of_splice_bound {U : Type*}
    (G : SimpleGraph U) (X Y : Finset U) {s t n B : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hxy : X.card + Y.card = n)
    (hbound : ∀ A ⊆ X, ∀ D ⊆ Y,
      (∀ S ⊆ A, ¬ G.IsNClique s S) →
      (∀ T ⊆ D, ¬ Gᶜ.IsNClique t T) →
      A.card + D.card + B ≤ n) :
    B ≤ (cliquesIn G X s).card + (cliquesIn Gᶜ Y t).card := by
  obtain ⟨A, hA, hAf, hAc⟩ := exists_subset_no_clique G X hs
  obtain ⟨D, hD, hDf, hDc⟩ := exists_subset_no_clique Gᶜ Y ht
  have h := hbound A hA D hD hAf hDf
  omega

theorem color_load_lower (n c r b eR eB : ℚ)
    (hr : n ≤ c * r) (hb : n ≤ c * b)
    (heR : 0 ≤ eR) (heB : 0 ≤ eB) :
    n * (eR + eB) ≤ c * (eR * r + eB * b) := by
  have h₁ := mul_le_mul_of_nonneg_left hr heR
  have h₂ := mul_le_mul_of_nonneg_left hb heB
  calc
    n * (eR + eB) = eR * n + eB * n := by ring
    _ ≤ eR * (c * r) + eB * (c * b) := add_le_add h₁ h₂
    _ = c * (eR * r + eB * b) := by ring

/-- Exact algebraic collision floor once the two color coverage and edge
count hypotheses have been supplied. The probability/counting part is
still written mathematics, not formalized here. -/
theorem collision_floor (B h n c r b eR eB rho : ℚ)
    (hn : 0 < n) (hh : 0 < h) (hrho : 0 ≤ rho)
    (hr : n ≤ c * r) (hb : n ≤ c * b)
    (heR : 0 ≤ eR) (heB : 0 ≤ eB)
    (hedge : eR + eB = B * h / 2) :
    rho * B / 2 ≤ rho * c * (eR * r + eB * b) / (h * n) := by
  apply (le_div_iff₀ (mul_pos hh hn)).2
  calc
    rho * B / 2 * (h * n) = rho * (n * (eR + eB)) := by rw [hedge]; ring
    _ ≤ rho * (c * (eR * r + eB * b)) :=
      mul_le_mul_of_nonneg_left (color_load_lower n c r b eR eB hr hb heR heB) hrho
    _ = rho * c * (eR * r + eB * b) := by ring

#print axioms compl_rowSplice
#print axioms rowSplice_cliqueFree_of_caps
#print axioms partition_census_of_splice_bound
#print axioms color_load_lower
#print axioms collision_floor

end Erdos77VertexPattern
