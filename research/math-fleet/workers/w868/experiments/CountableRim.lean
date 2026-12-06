import W868Draft.PaletteRim
import W868Draft.FiniteShift

namespace W868

open SimpleGraph

/-- One countably infinite triangle-free graph with one fixed symmetric edge
labelling defeats every uniformly bounded spoke assignment. A single
unbounded assignment nevertheless avoids every conflict. -/
theorem countable_rim_separates_budgets :
    ∃ (W : Type) (_ : Countable W) (_ : Infinite W) (G : SimpleGraph W) (c : W → W → ℕ),
      G.CliqueFree 3 ∧ (∀ x y, c x y = c y x) ∧
      (∀ k (d : W → ℕ), (∀ x, d x < k) →
        ∃ x y, G.Adj x y ∧ d x = c x y ∧ d y = c x y) ∧
      (∃ d : W → ℕ, ∀ x y, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) := by
  classical
  let R (k : ℕ) : PaletteRim k :=
    (finite_palette_obstructions exists_finite_triangleFree_not_colorable k).some
  let (k : ℕ) : Fintype (R k).V := (R k).finite
  let W := (k : ℕ) × (R k).V
  let point (k : ℕ) : (R (k+1)).V :=
    ((R (k+1)).blocks (fun _ => 0) (fun _ => Nat.zero_lt_succ k)).choose
  let rep (k : ℕ) : W := ⟨k+1, point k⟩
  have many : Infinite W := Infinite.of_injective rep (by
    intro i j h
    exact Nat.succ.inj (congrArg Sigma.fst h))
  let G : SimpleGraph W := {
    Adj := fun p q => ∃ h : p.1 = q.1, (R q.1).graph.Adj (h ▸ p.2) q.2
    symm := ⟨by
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨eij, e⟩
      change i = j at eij
      subst j
      exact ⟨rfl, e.symm⟩⟩
    loopless := ⟨by
      rintro ⟨i, x⟩ ⟨h, e⟩
      exact e.ne rfl⟩ }
  let c : W → W → ℕ := fun ⟨i, x⟩ ⟨j, y⟩ =>
    if h : i = j then (R j).label (h ▸ x) y else 0
  refine ⟨W, inferInstanceAs (Countable ((k : ℕ) × (R k).V)), many, G, c, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨⟨i,x⟩, ⟨j,y⟩, ⟨k,z⟩, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨eij, exy⟩ := hxy
    dsimp only at eij
    subst j
    obtain ⟨eik, exz⟩ := hxz
    dsimp only at eik
    subst k
    obtain ⟨_, eyz⟩ := hyz
    exact (R i).triangleFree {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨exy, exz, eyz⟩)
  · rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j
    · subst j
      simpa [c] using (R i).label_symm x y
    · simp [c, h, Ne.symm h]
  · intro k d bound
    obtain ⟨x, y, e, ex, ey⟩ := (R k).blocks (fun v => d ⟨k, v⟩) (fun v => bound ⟨k, v⟩)
    exact ⟨⟨k, x⟩, ⟨k, y⟩, ⟨rfl, e⟩, by simpa [c] using ex, by simpa [c] using ey⟩
  · refine ⟨Sigma.fst, ?_⟩
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨eij, e⟩ ⟨equal, _⟩
    dsimp only at eij
    subst j
    have bound := (R i).label_lt x y e
    have backward : i = (R i).label x y := by simpa [c] using equal
    exact (Nat.ne_of_lt bound) backward.symm

end W868

#print axioms W868.countable_rim_separates_budgets
