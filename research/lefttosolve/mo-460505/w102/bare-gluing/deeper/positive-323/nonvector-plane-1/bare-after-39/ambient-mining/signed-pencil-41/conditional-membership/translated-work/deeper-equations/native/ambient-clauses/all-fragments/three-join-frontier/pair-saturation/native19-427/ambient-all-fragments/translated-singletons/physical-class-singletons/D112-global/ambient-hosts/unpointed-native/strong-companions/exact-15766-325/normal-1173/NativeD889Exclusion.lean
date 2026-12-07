import Init

namespace NativeD889Exclusion

def original : List Nat := [322, 323, 324, 325, 326, 328, 329, 330, 336, 338, 340, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 416, 417, 418, 419, 420, 421, 9171, 9172, 9197, 9198, 9199, 9276, 9277]
def earlier : List Nat := [322, 323, 324, 325, 326, 328, 329, 330, 336, 338, 340, 356, 357, 358, 384, 390, 421]
def normal1455 : List Nat := [9171, 9172]
def normal891 : List Nat := [383, 385, 386, 387, 388, 389, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 416, 417, 418, 419, 420]
def normal1173 : List Nat := [343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 9197, 9198, 9199, 9276, 9277]

theorem native_partition :
    original.all (fun i => earlier.contains i || normal1455.contains i ||
      normal891.contains i || normal1173.contains i) = true := by decide

theorem cardinalities :
    original.length = 83 ∧ earlier.length = 17 ∧ normal1455.length = 2 ∧
    normal891.length = 23 ∧ normal1173.length = 41 := by decide

/-- Combine the four independently replayed lists of complete physical preorders. -/
theorem no_native_witness (P : Nat → Prop)
    (h₀ : ∀ i ∈ earlier, ¬ P i) (h₁ : ∀ i ∈ normal1455, ¬ P i)
    (h₂ : ∀ i ∈ normal891, ¬ P i) (h₃ : ∀ i ∈ normal1173, ¬ P i)
    (h : ∃ i ∈ original, P i) : False := by
  obtain ⟨i, hi, hp⟩ := h
  have present := List.all_eq_true.mp native_partition i hi
  simp only [Bool.or_eq_true, List.contains_iff_mem] at present
  rcases present with ((h | h) | h) | h
  · exact h₀ i h hp
  · exact h₁ i h hp
  · exact h₂ i h hp
  · exact h₃ i h hp

theorem ruled_out_signed_pair (D : Nat → Nat) (P : Nat → Prop)
    (coverage : D 112 = 1637 → D 889 = 261 → ∃ i ∈ original, P i)
    (h₀ : ∀ i ∈ earlier, ¬ P i) (h₁ : ∀ i ∈ normal1455, ¬ P i)
    (h₂ : ∀ i ∈ normal891, ¬ P i) (h₃ : ∀ i ∈ normal1173, ¬ P i)
    (h : D 112 = 1637) : D 889 ≠ 261 := by
  intro t
  exact no_native_witness P h₀ h₁ h₂ h₃ (coverage h t)

theorem both_255_lifts (D : Nat → Nat)
    (linked : D 889 = 261 ↔ D 255 = 1357 ∨ D 255 = 1895)
    (no889 : D 889 ≠ 261) : D 255 ≠ 1357 ∧ D 255 ≠ 1895 :=
  ⟨fun h => no889 (linked.mpr (Or.inl h)), fun h => no889 (linked.mpr (Or.inr h))⟩

theorem reciprocal (D : Nat → Nat) (excluded : D 112 = 1637 → D 889 ≠ 261)
    (h : D 889 = 261) : D 112 ≠ 1637 := fun t => excluded t h

def plus (x y : Nat) : Nat :=
  ((List.range 7).map (fun j => (((x / 3^j) % 3 + (y / 3^j) % 3) % 3) * 3^j)).sum

def neg (x : Nat) := plus x x
def rep (x : Nat) := min x (neg x)
def arms (x t : Nat) := [x, rep (plus x t), rep (plus x (neg t))]

theorem physical_arms :
    arms 889 261 = [889,1123,1357] ∧ arms 255 1357 = [255,874,1129] ∧
    arms 255 1895 = [255,1129,874] := by decide

end NativeD889Exclusion

#print axioms NativeD889Exclusion.native_partition
#print axioms NativeD889Exclusion.cardinalities
#print axioms NativeD889Exclusion.no_native_witness
#print axioms NativeD889Exclusion.ruled_out_signed_pair
#print axioms NativeD889Exclusion.both_255_lifts
#print axioms NativeD889Exclusion.reciprocal
#print axioms NativeD889Exclusion.physical_arms
