module
public import CoreCriticality

public section
namespace E19Obstruction

/-- In a critical family, each available color already occurs on a neighbor of
the removed row, for every proper coloring of the remaining rows. -/
theorem all_colors_on_neighbors {k : Nat} (b : Nat) (tail : List Nat) (fresh : b ∉ tail)
    (failed : ¬ ∃ c : Nat → Fin k,
      (b::tail).Pairwise fun u v => c u = c v → u &&& v = 0)
    (paint : Nat → Fin k) (proper : tail.Pairwise fun u v => paint u = paint v → u &&& v = 0)
    (color : Fin k) : ∃ v ∈ tail, paint v = color ∧ b &&& v ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro no
  apply failed
  let extend (v : Nat) := if v = b then color else paint v
  refine ⟨extend, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
  · intro v hv same
    have different : v ≠ b := fun e => fresh (e ▸ hv)
    have old : paint v = color := by simpa only [extend, if_pos rfl, if_neg different] using same.symm
    exact Classical.byContradiction fun meet => no ⟨v,hv,old,meet⟩
  · apply proper.imp_of_mem
    intro x y hx hy h eq
    apply h
    simpa only [extend, if_neg (show x ≠ b from fun e => fresh (e ▸ hx)),
      if_neg (show y ≠ b from fun e => fresh (e ▸ hy))] using eq

/-- The selected neighbors are different because their old colors are different. -/
theorem distinct_neighbors {k : Nat} (b : Nat) (rest : List Nat) (fresh : b ∉ rest)
    (failed : ¬ ∃ c : Nat → Fin k,
      (b::rest).Pairwise fun u v => c u = c v → u &&& v = 0)
    (paint : Nat → Fin k) (proper : rest.Pairwise fun u v => paint u = paint v → u &&& v = 0) :
    ∃ pick : Fin k → Nat, (∀ c, pick c ∈ rest ∧ paint (pick c) = c ∧ b &&& pick c ≠ 0) ∧
      ∀ c d, pick c = pick d → c = d := by
  classical
  have hit := all_colors_on_neighbors b rest fresh failed paint proper
  let pick (c : Fin k) := Classical.choose (hit c)
  have witness (c : Fin k) : pick c ∈ rest ∧ paint (pick c) = c ∧ b &&& pick c ≠ 0 :=
    Classical.choose_spec (hit c)
  exact ⟨pick, witness, fun c d h => (witness c).2.1.symm.trans ((congrArg paint h).trans (witness d).2.1)⟩

#print axioms all_colors_on_neighbors
#print axioms distinct_neighbors
end E19Obstruction
