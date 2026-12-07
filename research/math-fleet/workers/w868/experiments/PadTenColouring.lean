import W868Draft.PadTen

namespace W868.CriticalBlocks

/-- Padding a critical graph preserves a chosen centre, its four witnessed
neighbour colours, and a colouring proper away from it. -/
theorem pad_ten_colouring {V : Type*} [Fintype V] (G : SimpleGraph V)
    (small : Fintype.card V ≤ 10) (free : G.CliqueFree 4) (hard : ¬G.Colorable 4)
    (v : V) (c : V → Fin 4)
    (off : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y)
    (seen : ∀ i : Fin 4, ∃ x, G.Adj v x ∧ c x=i) :
    ∃ (H : SimpleGraph (Fin 10)) (w : Fin 10) (d : Fin 10 → Fin 4),
      H.CliqueFree 4 ∧ ¬H.Colorable 4 ∧
      (∀ x y, x ≠ w → y ≠ w → H.Adj x y → d x ≠ d y) ∧
      ∀ i : Fin 4, ∃ x, H.Adj w x ∧ d x=i := by
  classical
  obtain ⟨H,copy,noK,_,bad,isolated⟩ := pad_to_ten G small free hard
  let d (y : Fin 10) := if h : y ∈ Set.range copy then c h.choose else 0
  have atCopy (u : V) : d (copy u) = c u := by
    simp [d]
  refine ⟨H,copy v,d,noK,bad,?_,?_⟩
  · intro x y xv yv xy
    have cover (t s : Fin 10) (adj : H.Adj t s) : t ∈ Set.range copy := by
      by_contra lack
      exact isolated t lack s adj
    obtain ⟨u,rfl⟩ := cover x y xy
    obtain ⟨t,rfl⟩ := cover y (copy u) xy.symm
    rw [atCopy,atCopy]
    exact off u t (fun h => xv (congrArg copy h)) (fun h => yv (congrArg copy h))
      (copy.map_rel_iff.mp xy)
  · intro i
    obtain ⟨u,edge,colour⟩ := seen i
    exact ⟨copy u,copy.map_rel_iff.mpr edge,(atCopy u).trans colour⟩

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.pad_ten_colouring
