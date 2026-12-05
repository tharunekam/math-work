import RegularOrders

/-! A translation-invariant simple graph on cyclic labels cannot simultaneously
have unique common neighbors and degree above two. -/
namespace Ramsey552.PrimeCyclicGraph
open EdgePentagons RegularOrders

theorem degree_bound {n k : Nat} [NeZero n] (G : Graph (Fin n)) (reg : Degree G k)
    (translations : ∀u v z : Fin n,G.adj u v→G.adj (u+z) (v+z)) : k≤2 := by
  apply Classical.byContradiction
  intro tooMany
  obtain ⟨neighbors,inj,cover⟩:=reg 0
  let a : Fin k:=⟨0,by omega⟩
  let b : Fin k:=⟨1,by omega⟩
  let c : Fin k:=⟨2,by omega⟩
  have hit (i : Fin k) : G.adj 0 (neighbors i):=(cover _).mpr ⟨i,rfl⟩
  have inverse (i j : Fin k) (ij:i≠j) : neighbors i+neighbors j=0 := by
    apply Classical.byContradiction
    intro nonzero
    have toI:=translations _ _ (neighbors i) (hit j)
    have toJ:=translations _ _ (neighbors j) (hit i)
    rw [Fin.zero_add,Lean.Grind.Fin.add_comm (neighbors j)] at toI
    rw [Fin.zero_add] at toJ
    exact ij (inj i j (G.unique (Ne.symm nonzero) (hit i) (G.symm toI) (hit j) (G.symm toJ)))
  have ab:=inverse a b (by intro eq;have v:=congrArg Fin.val eq;dsimp [a,b] at v;omega)
  have ac:=inverse a c (by intro eq;have v:=congrArg Fin.val eq;dsimp [a,c] at v;omega)
  have bc : neighbors b=neighbors c := by grind +ring
  have eq:=congrArg Fin.val (inj b c bc)
  dsimp [b,c] at eq;omega

#print axioms degree_bound
end Ramsey552.PrimeCyclicGraph
