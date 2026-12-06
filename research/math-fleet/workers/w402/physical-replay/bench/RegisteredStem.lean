import RegisteredHintedGuard
import ConcreteStem

/-! The actual row-zero extension at name four forces a dyadic cycle under the registered distance-six hypotheses. -/

namespace W402.EndpointSample.RegisteredStem
open SimpleGraph W402.GrowthProgram

def edges : W402Shell.EdgeList :=
  [(0,2),(0,7),(1,6),(1,8),(2,3),(2,7),(3,4),(3,9),(4,5),(4,9),(4,10),(4,12),(5,6),(5,11),(6,8),(7,12),(8,10),(10,13),(11,14),(11,16),(13,15),(13,17)]

theorem has_dyadic_cycle {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {xs : List V} (p : W402Shell.Placement G a b xs 18 edges)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z, z ≠ a → z ≠ b → 3 ≤ G.degree z)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ z, G.Adj a z ∨ G.Adj b z → G.degree z = 3) (cap : Fintype.card V ≤ 21) :
    ∃ e : Nat, 2 ≤ e ∧ cycleGraph (2^e) ⊑ G := by
  by_contra missing
  have w : World G a b false :=
    ⟨cap, floor, ordinary, atA, atB, fun z h => (near z h).le, by simp,
     fun e he found => missing ⟨e,he,found⟩⟩
  have placed := registered_placement p cap
  have matrix : edgeBits edges = 0x800000800008000008000a100000090050080021100000600044200401400122002140016280008500008900050000084 := by decide +kernel
  rw [matrix] at placed
  exact W402.EndpointSample.Stem.impossible w placed

end W402.EndpointSample.RegisteredStem

#print axioms W402.EndpointSample.RegisteredStem.has_dyadic_cycle
