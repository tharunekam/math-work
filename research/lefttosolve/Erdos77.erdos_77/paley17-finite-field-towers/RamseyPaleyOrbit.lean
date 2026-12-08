import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

namespace Erdos77PaleyOrbit

/-- Adjacency in the fixed Paley graph on seventeen residues. -/
def adjacent (i j : Nat) : Bool :=
  [1, 2, 4, 8, 9, 13, 15, 16].contains ((17 + i % 17 - j % 17) % 17)

/-- One member of the reflection pair {i+1, -(i+1)}. -/
def signedRep (i : Fin 8) (s : Bool) : Nat :=
  if s then 16 - i.val else i.val + 1

/-- Preserving this particular pair's adjacency forces the two signs to agree. -/
def forcesEqual (i j : Fin 8) : Prop :=
  ∀ a b : Bool, adjacent (signedRep i a) (signedRep j b) =
    adjacent (i.val + 1) (j.val + 1) → a = b

instance (i j : Fin 8) : Decidable (forcesEqual i j) := by
  unfold forcesEqual
  infer_instance

/-- The sign constraints connect every pair to the first one in two steps. -/
theorem two_steps_to_first (i : Fin 8) :
    ∃ j : Fin 8, forcesEqual i j ∧ forcesEqual j 0 :=
  (by decide +kernel : ∀ k : Fin 8, ∃ j : Fin 8, forcesEqual k j ∧ forcesEqual j 0) i

/-- A permutation respecting all eight reflection pairs and the adjacency of the
eight positive representatives is the identity or the common reflection on the pairs. -/
theorem sign_rigidity (s : Fin 8 → Bool)
    (h : ∀ i j : Fin 8, adjacent (signedRep i (s i)) (signedRep j (s j)) =
      adjacent (i.val + 1) (j.val + 1)) (i : Fin 8) : s i = s 0 := by
  rcases two_steps_to_first i with ⟨j, hij, hj⟩
  exact (hij (s i) (s j) (h i j)).trans (hj (s j) (s 0) (h j 0))

def pairRepresentative (x : Nat) : Nat :=
  min (x % 17) ((17 - x % 17) % 17)

/-- The square multiplier 2 rotates the four square reflection pairs and
preserves all edges of the original graph. -/
theorem doubling_preserves (i j : Fin 17) :
    adjacent (2 * i.val) (2 * j.val) = adjacent i.val j.val :=
  (by decide +kernel : ∀ a b : Fin 17,
    adjacent (2 * a.val) (2 * b.val) = adjacent a.val b.val) i j

def quotientOrder (j : Fin 4) : Nat :=
  if j.val = 0 then 1 else if j.val = 2 then 2 else 4

/-- Every nonidentity pair rotation, lifted to either possible multiplier,
doubles its order on the seventeen vertices. -/
theorem nontrivial_lift_order (j : Fin 4) (c : Fin 17) (hj : j.val ≠ 0)
    (hc : pairRepresentative c.val = pairRepresentative (2 ^ j.val)) :
    c.val ^ quotientOrder j % 17 = 16 ∧ c.val ^ (2 * quotientOrder j) % 17 = 1 ∧
    ∀ k : Fin 8, 0 < k.val → k.val < 2 * quotientOrder j → c.val ^ k.val % 17 ≠ 1 :=
  (by decide +kernel : ∀ i : Fin 4, ∀ d : Fin 17, i.val ≠ 0 →
    pairRepresentative d.val = pairRepresentative (2 ^ i.val) →
    d.val ^ quotientOrder i % 17 = 16 ∧ d.val ^ (2 * quotientOrder i) % 17 = 1 ∧
    ∀ k : Fin 8, 0 < k.val → k.val < 2 * quotientOrder i → d.val ^ k.val % 17 ≠ 1)
    j c hj hc

theorem identity_pair_lifts (c : Fin 17) (h : pairRepresentative c.val = 1) :
    c.val = 1 ∨ c.val = 16 :=
  (by decide +kernel : ∀ d : Fin 17, pairRepresentative d.val = 1 →
    d.val = 1 ∨ d.val = 16) c h

end Erdos77PaleyOrbit

#print axioms Erdos77PaleyOrbit.two_steps_to_first
#print axioms Erdos77PaleyOrbit.sign_rigidity
#print axioms Erdos77PaleyOrbit.doubling_preserves
#print axioms Erdos77PaleyOrbit.nontrivial_lift_order
#print axioms Erdos77PaleyOrbit.identity_pair_lifts
