import ThirteenWordOrbitCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

namespace Erdos132.ThirteenFingerprint

open Finset
abbrev Vertex := Fin 13
abbrev Colour := Fin 8

def digit (w : ℕ) (i j : Vertex) : Colour :=
  ⟨Erdos132.ThirteenWordOrbit.colour w i.val j.val, Nat.mod_lt _ (by decide)⟩

def mark (w : ℕ) (c : Colour) (i j : Vertex) : ℕ :=
  if i=j then 0 else if digit w i j=c then 1 else 0

def degree (w : ℕ) (c : Colour) (i : Vertex) : ℕ := ∑ j, mark w c i j
def mass (w : ℕ) (c : Colour) : ℕ := ∑ i, degree w c i

/-- This is four times the sum over colours of the squared unordered
edge count times the sum of cubed local degrees. -/
def fingerprint (w : ℕ) : ℕ := ∑ c, (mass w c)^2 * (∑ i, (degree w c i)^3)


end Erdos132.ThirteenFingerprint
