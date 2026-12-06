import RegularExceptionalModelsGeometry
import ThirteenCutCore

namespace Erdos132.RegularExceptionalModels

open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.PlanarGram (Plane)

private def label (w : ℕ) (i j : Vertex) : Fin 8 :=
  ⟨colour w i j, Nat.mod_lt _ (by decide)⟩

/-- A Euclidean realization that preserves and reflects the entire edge-color
equality relation, including no spurious coincident distances. -/
def Realizable (w : ℕ) : Prop :=
  ∃ f : Vertex ↪ Plane, ∀ i j k l : Vertex, i < j → k < l →
    (colour w i j = colour w k l ↔ dist (f i) (f j) = dist (f k) (f l))

private theorem of_slots (w : ℕ) (s : Vertex → Slot) (v : Fin 8 → ℕ)
    (hs : ∀ i j, s i = s j → i = j) (hv : ∀ i j, v i = v j → i = j)
    (fit : ∀ i j, i < j → row (s i) (s j) = v (label w i j)) : Realizable w := by
  let slots : Vertex ↪ Slot := ⟨s,fun {i j} h => hs i j h⟩
  refine ⟨slots.trans siteEmbedding,?_⟩
  intro i j k l ij kl
  change colour w i j = colour w k l ↔ dist (site (s i)) (site (s j)) = dist (site (s k)) (site (s l))
  rw [length_iff,fit i j ij,fit k l kl]
  constructor
  · intro h
    exact congrArg v (Fin.ext h)
  · intro h
    exact congrArg Fin.val (hv _ _ h)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def sites151 : Vertex → Slot := ![0, 104, 52, 39, 117, 143, 91, 65, 13, 156, 78, 26, 130]
private def colors151 : Fin 8 → ℕ := ![52, 39, 13, 65, 26, 78, 96, 97]

theorem model151 : Realizable
    30768374290079373291504606938789421191324857571732865452409839526464 :=
  of_slots _ sites151 colors151 (by decide) (by decide) (by decide)

private def sites213 : Vertex → Slot := ![108, 96, 120, 84, 48, 0, 12, 36, 72, 132, 24, 60, 156]
private def colors213 : Fin 8 → ℕ := ![12, 24, 60, 48, 72, 36, 26, 97]

theorem model213 : Realizable
    23607198909705857174842828062252089201730392842455958701232122808579136 :=
  of_slots _ sites213 colors213 (by decide) (by decide) (by decide)

private def sites214 : Vertex → Slot := ![0, 12, 144, 24, 60, 108, 96, 72, 36, 132, 120, 84, 48]
private def colors214 : Fin 8 → ℕ := ![12, 24, 60, 48, 72, 36, 96, 97]

theorem model214 : Realizable
    19278895176082021569528104405243011183490422773500940500673974007575616 :=
  of_slots _ sites214 colors214 (by decide) (by decide) (by decide)

end Erdos132.RegularExceptionalModels

#print axioms Erdos132.RegularExceptionalModels.model151
#print axioms Erdos132.RegularExceptionalModels.model213
#print axioms Erdos132.RegularExceptionalModels.model214
