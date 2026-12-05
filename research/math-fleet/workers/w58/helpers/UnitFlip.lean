import Mathlib

/-!
# Independent sets in the overlap with a single-coordinate translate

Split a graph into two layers. In the overlap with its layer swap, both
horizontal layers have the same edge relation. At a retained rung the two
copies of its site cannot both be selected. Folding an independent pair of
slices produces a single independent site set with an exact count.
-/

open scoped Classical

namespace MathFleet.W58.UnitFlip

variable {V : Type*}

def independent (K : SimpleGraph V) (s : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → ¬ K.Adj x y

variable [DecidableEq V]

def foldSites (T X Y : Finset V) : Finset V :=
  (X ∩ Y) ∪ (T ∩ (X ∪ Y))

theorem fold_independent (K : SimpleGraph V) (T X Y : Finset V)
    (hT : independent K T) (hX : independent K X) (hY : independent K Y) :
    independent K (foldSites T X Y) := by
  intro a b ha hb hab
  change a ∈ foldSites T X Y at ha
  change b ∈ foldSites T X Y at hb
  simp only [foldSites, Finset.mem_union, Finset.mem_inter] at ha hb
  rcases ha with ⟨ax, ay⟩ | ⟨at', ax | ay⟩ <;>
    rcases hb with ⟨bx, by'⟩ | ⟨bt, bx | by'⟩ <;>
    first | exact hX ax bx hab | exact hY ay by' hab | exact hT at' bt hab

variable [Fintype V]

theorem fold_count (T X Y : Finset V)
    (hr : ∀ v ∈ T, v ∈ X → v ∉ Y) :
    X.card + Y.card + T.card + (T ∪ (X ∪ Y))ᶜ.card =
      Fintype.card V + (foldSites T X Y).card := by
  have hd : Disjoint (X ∩ Y) (T ∩ (X ∪ Y)) := by
    apply Finset.disjoint_left.mpr
    intro v hxy ht
    exact hr v (Finset.mem_inter.mp ht).1 (Finset.mem_inter.mp hxy).1
      (Finset.mem_inter.mp hxy).2
  rw [foldSites, Finset.card_union_of_disjoint hd, Finset.card_compl]
  have h₁ := Finset.card_union_add_card_inter X Y
  have h₂ := Finset.card_union_add_card_inter T (X ∪ Y)
  have h₃ := Finset.card_le_univ (T ∪ (X ∪ Y))
  omega

def commonHorizontal (H : SimpleGraph (Bool × V)) : SimpleGraph V :=
  H.comap (fun v => (false, v)) ⊓ H.comap (fun v => (true, v))

def swapOverlap (H : SimpleGraph (Bool × V)) : SimpleGraph (Bool × V) :=
  H ⊓ H.comap (fun v => (!v.1, v.2))

def slices (X Y : Finset V) : Set (Bool × V) :=
  {p | if p.1 then p.2 ∈ Y else p.2 ∈ X}

/-- An independent set in the actual swap overlap folds to an independent
site set. Any excess over half the vertices improves the crossing set. -/
theorem swap_gain (H : SimpleGraph (Bool × V)) (T X Y : Finset V)
    (hRung : ∀ v ∈ T, H.Adj (false, v) (true, v))
    (hT : independent (commonHorizontal H) T)
    (h : independent (swapOverlap H) (slices X Y)) :
    independent (commonHorizontal H) (foldSites T X Y) ∧
      X.card + Y.card + T.card ≤ Fintype.card V + (foldSites T X Y).card := by
  have hX : independent (commonHorizontal H) X := by
    intro a b ha hb hab
    exact h (x := (false, a)) (y := (false, b)) ha hb ⟨hab.1, hab.2⟩
  have hY : independent (commonHorizontal H) Y := by
    intro a b ha hb hab
    exact h (x := (true, a)) (y := (true, b)) ha hb ⟨hab.2, hab.1⟩
  have hr : ∀ v ∈ T, v ∈ X → v ∉ Y := by
    intro v ht hx hy
    exact h (x := (false, v)) (y := (true, v)) hx hy
      ⟨hRung v ht, (hRung v ht).symm⟩
  refine ⟨fold_independent _ _ _ _ hT hX hY, ?_⟩
  have := fold_count T X Y hr
  omega

/-- An additive optimality deficit of d sites allows at most d sites above
half in the overlap, uniformly over all independent pairs of slices. -/
theorem swap_bound (H : SimpleGraph (Bool × V)) (T X Y : Finset V) (d : ℕ)
    (hRung : ∀ v ∈ T, H.Adj (false, v) (true, v))
    (hT : independent (commonHorizontal H) T)
    (hmax : ∀ S : Finset V, independent (commonHorizontal H) S → S.card ≤ T.card + d)
    (h : independent (swapOverlap H) (slices X Y)) :
    X.card + Y.card ≤ Fintype.card V + d := by
  obtain ⟨hS, hcount⟩ := swap_gain H T X Y hRung hT h
  have := hmax _ hS
  omega

#print axioms fold_independent
#print axioms fold_count
#print axioms swap_gain
#print axioms swap_bound

end MathFleet.W58.UnitFlip
