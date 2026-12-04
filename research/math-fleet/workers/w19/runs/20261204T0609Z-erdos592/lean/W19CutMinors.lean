/- SPDX-License-Identifier: Apache-2.0
At a single physical cut, one pair of increasing sequences realizes a
unit-determinant adjacency minor of every size, over every coefficient ring.
-/
import W19CutNeighborhoods
import Mathlib.LinearAlgebra.Matrix.Block

namespace W19CutMinors
open Ordinal Set W19InducedHalfGraph W19SeparatedOrdinalLadder
universe u v
noncomputable section
open scoped Classical
variable {V : Type u} [LinearOrder V]
def matrix (R : Type v) [CommRing R] (G : SimpleGraph V) (a b : ℕ→V) (n : ℕ) :
    Matrix (Fin n) (Fin n) R := fun i j=>if G.Adj (a i) (b j) then 1 else 0

def certificate (G : SimpleGraph V) (c : V) (a b : ℕ→V) : Prop :=
  StrictMono a ∧ StrictMono b ∧ (∀ i,a i<c) ∧ (∀ j,c≤b j) ∧
  ∀ (R : Type v) [CommRing R] (n : ℕ),(matrix R G a b n).det=1

theorem minors (G : SimpleGraph V) (e : ladder ↪g G) (ordered : Ordered e) :
    ∃ c a b,certificate.{u,v} G c a b := by
  obtain ⟨ml,mr,sep⟩ := ordered
  let l (i : ℕ) := e (.inl i)
  let r (i : ℕ) := e (.inr i)
  have edge (i j : ℕ) : G.Adj (l i) (r j) ↔ i≤j := e.map_rel_iff
  rcases sep with lr|rl
  · refine ⟨r 0,l,r,ml,mr,fun i=>lr i 0,fun j=>mr.monotone (Nat.zero_le j),?_⟩
    intro R _ n
    have upper : (matrix R G l r n).IsUpperTriangular := by
      intro i j lt
      exact if_neg (fun h=>lt.not_ge ((edge i j).mp h))
    rw [Matrix.det_of_isUpperTriangular upper]
    simp [matrix,edge]
  · refine ⟨l 0,r,l,mr,ml,fun j=>rl 0 j,fun i=>ml.monotone (Nat.zero_le i),?_⟩
    intro R _ n
    have lower : (matrix R G r l n).IsLowerTriangular := by
      intro i j lt
      exact if_neg (fun h=>lt.not_ge ((edge j i).mp h.symm))
    rw [Matrix.det_of_isLowerTriangular _ lower]
    have diag (i : Fin n) : G.Adj (r i) (l i) := ((edge i i).mpr le_rfl).symm
    simp [matrix,diag]

theorem ordinal (δ : Ordinal.{0}) (hc : δ.card≤Cardinal.aleph0)
    (G : SimpleGraph (ω^δ).ToType) (free : G.CliqueFree 3)
    (bad : ¬∃ I : Set (ω^δ).ToType,G.IsIndepSet I ∧ typeLT I=ω^δ) :
    ∃ c a b, certificate.{0,v} G c a b := by
  obtain ⟨e,ord⟩ := W19SeparatedOrdinalLadder.ordinal δ hc G free bad
  exact minors G e ord
end
end W19CutMinors
