import Mathlib

namespace W868

private abbrev ShiftVertex (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

private def shiftGraph (m : ℕ) : SimpleGraph (ShiftVertex m) where
  Adj x y := x.1.2 = y.1.1 ∨ y.1.2 = x.1.1
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun x h => h.elim (fun e => x.2.ne e.symm) (fun e => x.2.ne e.symm)⟩

private theorem shift_triangle_free (m : ℕ) : (shiftGraph m).CliqueFree 3 := by
  classical
  intro s h
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp h
  have ends {a b : ShiftVertex m} (e : (shiftGraph m).Adj a b) :
      a.1.2.val = b.1.1.val ∨ b.1.2.val = a.1.1.val := by
    rcases e with h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (congrArg Fin.val h)
  have hx : x.1.1.val < x.1.2.val := x.2
  have hy : y.1.1.val < y.1.2.val := y.2
  have hz : z.1.1.val < z.1.2.val := z.2
  rcases ends hxy with hxy | hxy <;>
    rcases ends hxz with hxz | hxz <;>
    rcases ends hyz with hyz | hyz <;> omega

/-- The finite shift graph on the increasing pairs of `2 ^ t + 1` points
has no triangles and cannot be properly coloured with `t` colours. -/
theorem exists_finite_triangleFree_not_colorable (t : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.CliqueFree 3 ∧ ¬ G.Colorable t := by
  classical
  let m := 2 ^ t + 1
  refine ⟨ShiftVertex m, inferInstance, shiftGraph m, shift_triangle_free m, ?_⟩
  rintro ⟨c⟩
  let colors (i : Fin m) : Finset (Fin t) :=
    Finset.univ.filter (fun a => ∃ (j : Fin m) (h : i < j), c ⟨(i, j), h⟩ = a)
  have separates {i j : Fin m} (hij : i < j) : colors i ≠ colors j := by
    intro eq
    let x : ShiftVertex m := ⟨(i, j), hij⟩
    have own : c x ∈ colors i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hij, rfl⟩
    have other : c x ∈ colors j := by rwa [← eq]
    obtain ⟨k, hjk, hk⟩ := (Finset.mem_filter.mp other).2
    let y : ShiftVertex m := ⟨(j, k), hjk⟩
    have edge : (shiftGraph m).Adj x y := Or.inl rfl
    exact c.valid edge hk.symm
  have inj : Function.Injective colors := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (separates h eq)
    · exact h
    · exact False.elim (separates h eq.symm)
  have bound := Fintype.card_le_of_injective colors inj
  have impossible : 2 ^ t + 1 ≤ 2 ^ t := by
    simpa only [Fintype.card_fin, Fintype.card_finset, m] using bound
  omega

end W868

#print axioms W868.exists_finite_triangleFree_not_colorable
