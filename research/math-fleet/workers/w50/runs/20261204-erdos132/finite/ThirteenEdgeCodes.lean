import ThirteenMatchingsCore

namespace Erdos132.ThirteenMatchings

/-- The ordinary bit-mask of an unordered vertex pair. -/
def vertexCode (i j : Fin 13) : Nat := (2^i.val) ||| (2^j.val)

def PairLaws (i j k l : Fin 13) : Prop :=
  (vertexCode i j = vertexCode k l ↔ (i=k ∧ j=l) ∨ (i=l ∧ j=k)) ∧
  (disjoint (vertexCode i j) (vertexCode k l) = true ↔ i≠k ∧ i≠l ∧ j≠k ∧ j≠l)

instance (i j k l : Fin 13) : Decidable (PairLaws i j k l) := by
  unfold PairLaws
  infer_instance

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

private theorem row0 : ∀ j k l : Fin 13, PairLaws 0 j k l := by decide
private theorem row1 : ∀ j k l : Fin 13, PairLaws 1 j k l := by decide
private theorem row2 : ∀ j k l : Fin 13, PairLaws 2 j k l := by decide
private theorem row3 : ∀ j k l : Fin 13, PairLaws 3 j k l := by decide
private theorem row4 : ∀ j k l : Fin 13, PairLaws 4 j k l := by decide
private theorem row5 : ∀ j k l : Fin 13, PairLaws 5 j k l := by decide
private theorem row6 : ∀ j k l : Fin 13, PairLaws 6 j k l := by decide
private theorem row7 : ∀ j k l : Fin 13, PairLaws 7 j k l := by decide
private theorem row8 : ∀ j k l : Fin 13, PairLaws 8 j k l := by decide
private theorem row9 : ∀ j k l : Fin 13, PairLaws 9 j k l := by decide
private theorem row10 : ∀ j k l : Fin 13, PairLaws 10 j k l := by decide
private theorem row11 : ∀ j k l : Fin 13, PairLaws 11 j k l := by decide
private theorem row12 : ∀ j k l : Fin 13, PairLaws 12 j k l := by decide

/-- Equality and disjointness of masks exactly express equality of unordered
pairs and disjointness of their endpoints, respectively. -/
theorem pair_laws (i j k l : Fin 13) : PairLaws i j k l := by
  match i with
  | ⟨0,_⟩ => exact row0 j k l
  | ⟨1,_⟩ => exact row1 j k l
  | ⟨2,_⟩ => exact row2 j k l
  | ⟨3,_⟩ => exact row3 j k l
  | ⟨4,_⟩ => exact row4 j k l
  | ⟨5,_⟩ => exact row5 j k l
  | ⟨6,_⟩ => exact row6 j k l
  | ⟨7,_⟩ => exact row7 j k l
  | ⟨8,_⟩ => exact row8 j k l
  | ⟨9,_⟩ => exact row9 j k l
  | ⟨10,_⟩ => exact row10 j k l
  | ⟨11,_⟩ => exact row11 j k l
  | ⟨12,_⟩ => exact row12 j k l
  | ⟨n+13,h⟩ => omega

theorem allowed {i j : Fin 13} (ne : i≠j)
    (outside : vertexCode i j ∉ ([3,12,48,192] : List Nat)) : vertexCode i j ∈ edges := by
  have table : ∀ a b : Fin 13, a≠b → vertexCode a b ∉ ([3,12,48,192] : List Nat) →
      vertexCode a b ∈ edges := by decide
  exact table i j ne outside

end Erdos132.ThirteenMatchings
#print axioms Erdos132.ThirteenMatchings.pair_laws
#print axioms Erdos132.ThirteenMatchings.allowed
