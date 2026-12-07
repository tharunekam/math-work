import W868Draft.DimacsGraphCounts
import W868Draft.RegistryWord
import Mathlib.Tactic.FinCases
import Std.Sat.CNF.Basic

namespace W868.GraphMaskLeaves

open SimpleGraph W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles Std.Sat

abbrev Clause := CNF.Clause Nat

private theorem positive {a : Nat → Bool} {c : Clause} {k : Nat} {sign : Bool}
    (member : (k,sign) ∈ c) (value : a k = sign) : CNF.Clause.eval a c = true :=
  List.any_eq_true.mpr ⟨(k,sign),member,by simp [value]⟩

private theorem at_edge {n : Nat} [NeZero n] (w : Supported n)
    (G : SimpleGraph (Fin n)) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k) (x y : Fin n) (lt : x < y) :
    a (edgeNumber n x y) = true ↔ G.Adj x y := by
  classical
  obtain ⟨mem,ends⟩ := from_pair w lt y.isLt
  rw [agrees _ mem]
  simp [edgeValue,edgePair,ends]

/-- A colour-map leaf is valid when every same-colour pair is either a
prescribed nonedge or occurs as a positive literal. -/
theorem colour_mask_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (mask : Fin n → Fin n → Option Bool) (numbering : ∀ (x y : Fin n) b, mask x y = some b →
      (G.Adj x y ↔ b=true)) (hard : ¬ G.Colorable 4) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k)
    (c : Clause) (f : Fin n → Fin 4)
    (cert : ∀ x y : Fin n, x < y → f x = f y →
      mask x y = some false ∨ (edgeNumber n x y,true) ∈ c) :
    CNF.Clause.eval a c = true := by
  classical
  by_contra bad
  apply hard
  have forward (x y : Fin n) (lt : x < y) (adj : G.Adj x y) (same : f x = f y) : False := by
    rcases cert x y lt same with absent | member
    · exact Bool.noConfusion ((numbering x y false absent).mp adj)
    · exact bad (positive member ((at_edge w G a agrees x y lt).mpr adj))
  refine ⟨Coloring.mk f ?_⟩
  intro x y adj eq
  rcases lt_or_gt_of_ne adj.ne with lt | gt
  · exact forward x y lt adj eq
  · exact forward y x gt adj.symm eq.symm

/-- A retained four-clique leaf lists all six edges, using either a
prescribed edge or a negative literal for each pair. -/
theorem clique_mask_leaf {n : Nat} [NeZero n] (w : Supported n) (G : SimpleGraph (Fin n))
    (mask : Fin n → Fin n → Option Bool) (numbering : ∀ (x y : Fin n) b, mask x y = some b →
      (G.Adj x y ↔ b=true)) (free : G.CliqueFree 4) (a : Nat → Bool)
    (agrees : ∀ k ∈ allVariables n, a k = edgeValue G k)
    (c : Clause) (q : Fin 4 → Fin n)
    (cert : ∀ i j : Fin 4, i < j → q i < q j ∧
      (mask (q i) (q j) = some true ∨ (edgeNumber n (q i) (q j),false) ∈ c)) :
    CNF.Clause.eval a c = true := by
  classical
  by_contra bad
  have inc : StrictMono q := fun i j lt => (cert i j lt).1
  have forward (i j : Fin 4) (lt : i < j) : G.Adj (q i) (q j) := by
    rcases (cert i j lt).2 with fixed | member
    · exact (numbering _ _ true fixed).mpr rfl
    · apply (at_edge w G a agrees _ _ (inc lt)).mp
      cases value : a (edgeNumber n (q i) (q j)) with
      | false => exact False.elim (bad (positive member value))
      | true => rfl
  apply free (Finset.univ.image q)
  refine ⟨?_, by simp [Finset.card_image_of_injective _ inc.injective]⟩
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  rcases lt_or_gt_of_ne (fun h => ne (congrArg q h)) with lt | gt
  · exact forward i j lt
  · exact (forward j i gt).symm

end W868.GraphMaskLeaves

#print axioms W868.GraphMaskLeaves.colour_mask_leaf
#print axioms W868.GraphMaskLeaves.clique_mask_leaf
