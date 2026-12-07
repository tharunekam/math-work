import W868Draft.GraphMaskLeaves

namespace W868.GraphLeaves

open SimpleGraph W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles Std.Sat

abbrev Clause := CNF.Clause Nat

theorem colour_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (p : Profile) (numbering : ∀ (x y : Fin n) b, prescribed p x y = some b →
      (G.Adj x y ↔ b=true)) (hard : ¬ G.Colorable 4) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k)
    (c : Clause) (f : Fin n → Fin 4)
    (cert : ∀ x y : Fin n, x < y → f x = f y →
      prescribed p x y = some false ∨ (edgeNumber n x y,true) ∈ c) :
    CNF.Clause.eval a c = true :=
  W868.GraphMaskLeaves.colour_mask_leaf w G (fun x y => prescribed p x y) numbering hard a agrees c f cert

theorem clique_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (p : Profile) (numbering : ∀ (x y : Fin n) b, prescribed p x y = some b →
      (G.Adj x y ↔ b=true)) (free : G.CliqueFree 4) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k)
    (c : Clause) (q : Fin 4 → Fin n)
    (cert : ∀ i j : Fin 4, i < j → q i < q j ∧
      (prescribed p (q i) (q j) = some true ∨ (edgeNumber n (q i) (q j),false) ∈ c)) :
    CNF.Clause.eval a c = true :=
  W868.GraphMaskLeaves.clique_mask_leaf w G (fun x y => prescribed p x y) numbering free a agrees c q cert

end W868.GraphLeaves

#print axioms W868.GraphLeaves.colour_leaf
#print axioms W868.GraphLeaves.clique_leaf
