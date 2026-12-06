import CanonicalPlacement
import HintedProgram
import PositiveEdgeList

/-! Feed the exact marked-placement premise of the registered shell search into a checked growth tree. -/

namespace W402.GrowthProgram
open SimpleGraph W402.EndpointMasks

theorem registered_placement {V : Type*} [Fintype V] {G : SimpleGraph V} {a b : V}
    {xs : List V} {n : Nat} {edges : W402Shell.EdgeList} (p : W402Shell.Placement G a b xs n edges)
    (cap : Fintype.card V ≤ 21) : Nonempty (Placement G.Adj a b ⟨n,edgeBits edges⟩) := by
  let f : Fin n → V := fun i => W402Shell.name xs a i.val
  have inj : Function.Injective f := fun i j eq => Fin.ext (W402Shell.placement_name_injective p i.isLt j.isLt eq)
  have atMost := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at atMost
  have large : 2 ≤ n := by
    have pair := congrArg List.length p.pair
    simp only [List.length_take, List.length_cons, List.length_nil] at pair
    rw [← p.size]
    omega
  have marks := W402Shell.placement_names p
  exact ⟨Placement.ofEdgeList edges (W402Shell.name xs a) (fun _ _ h => h.symm)
    (fun _ _ hi hj => W402Shell.placement_name_injective p hi hj) marks.1 marks.2
    large (atMost.trans cap) p.edges_hold⟩

theorem registered_hinted_guard {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} {n : Nat} {edges : W402Shell.EdgeList} (p : W402Shell.Placement G a b xs n edges)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ z, G.Adj a z ∨ G.Adj b z → G.degree z = 3) (cap : Fintype.card V ≤ 21)
    (bank : Nat → PathEntry) (hints : Board → Nat → List Nat)
    (verified : ∀ g x i, i ∈ hints g x → ∃ tail, (bank i).checked 22 tail = true)
    (program : Nat → Instruction) (fuel pc : Nat)
    (checked : check 21 false (hintedAllow false bank hints) program fuel ⟨n,edgeBits edges⟩ pc = true) :
    ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G := by
  by_contra missing
  have w : World G a b false :=
    ⟨cap, floor, ordinary, atA, atB, fun z h => (near z h).le, by simp,
     fun e he found => missing ⟨e,he,found⟩⟩
  exact checked_hinted_board_impossible w bank hints verified program fuel _ pc checked
    (registered_placement p cap)

end W402.GrowthProgram

#print axioms W402.GrowthProgram.registered_placement
#print axioms W402.GrowthProgram.registered_hinted_guard
