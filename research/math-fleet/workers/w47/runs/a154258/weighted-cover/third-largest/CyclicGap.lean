prelude
import SparsePairExclusion

namespace A154258.SparseOrbit

/-- A pair of congruence classes on the natural indices. The residues may
coincide or exceed their modulus. -/
structure ClassPair where
  period : Nat
  positive : 0 < period
  first : Nat
  second : Nat

def ClassPair.hits (p : ClassPair) (n : Nat) : Prop :=
  n % p.period = p.first % p.period ∨ n % p.period = p.second % p.period

def hitsAny (xs : List ClassPair) (n : Nat) : Prop :=
  ∃ p ∈ xs, p.hits n

section Character

open Lean.Grind

variable {R : Type} [CommRing R]

def ClassPair.asFactor (root : Nat → R) (p : ClassPair) : PairFactor R :=
  ⟨root p.period, root p.period ^ p.first, root p.period ^ p.second⟩

/-- The character on each cyclic factor may be chosen separately. -/
theorem character_detects_cover
    (root : Nat → R)
    (separates : ∀ d, 0 < d → ∀ n a, root d ^ n = root d ^ a ↔ n % d = a % d)
    (product_zero : ∀ a b : R, a * b = 0 ↔ a = 0 ∨ b = 0)
    (difference_zero : ∀ a b : R, a - b = 0 ↔ a = b) (one_ne_zero : (1 : R) ≠ 0)
    (xs : List ClassPair) (n : Nat) :
    evaluatePairs (xs.map (ClassPair.asFactor root)) n = 0 ↔ hitsAny xs n := by
  induction xs with
  | nil => simp [evaluatePairs, hitsAny, one_ne_zero]
  | cons p ps ih =>
    change (root p.period ^ n - root p.period ^ p.first) *
      (root p.period ^ n - root p.period ^ p.second) *
      evaluatePairs (ps.map (ClassPair.asFactor root)) n = 0 ↔ hitsAny (p :: ps) n
    rw [product_zero, product_zero, difference_zero, difference_zero, ih,
        separates p.period p.positive, separates p.period p.positive]
    simp only [hitsAny, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, hq, h⟩
      rcases hq with rfl | hm
      · exact Or.inl h
      · exact Or.inr ⟨q, hm, h⟩

/-- Covering 3^k consecutive natural indices by k pairs forces every
subsequent index into at least one pair of congruence classes. -/
theorem cyclic_gap_of_characters
    (root : Nat → R)
    (separates : ∀ d, 0 < d → ∀ n a, root d ^ n = root d ^ a ↔ n % d = a % d)
    (product_zero : ∀ a b : R, a * b = 0 ↔ a = 0 ∨ b = 0)
    (difference_zero : ∀ a b : R, a - b = 0 ↔ a = b) (one_ne_zero : (1 : R) ≠ 0)
    (xs : List ClassPair) (start : Nat)
    (covered : ∀ i < 3^xs.length, hitsAny xs (start+i)) :
    ∀ j, hitsAny xs (start+j) := by
  have equivalent := character_detects_cover root separates product_zero difference_zero one_ne_zero xs
  have zeros : ∀ i < 3^(xs.map (ClassPair.asFactor root)).length,
      evaluatePairs (xs.map (ClassPair.asFactor root)) (start+i) = 0 := by
    intro i hi
    exact (equivalent _).mpr (covered i (by simpa only [List.length_map] using hi))
  intro j
  exact (equivalent _).mp (grouped_interval _ start zeros j)

end Character

#print axioms cyclic_gap_of_characters

end A154258.SparseOrbit
