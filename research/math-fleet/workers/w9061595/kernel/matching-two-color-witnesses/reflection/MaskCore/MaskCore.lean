import PaletteReflect

namespace EFL11.MaskCore

def unionWith {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a ||| unionWith f as

theorem unionWith_bit {α : Type} (f : α → Nat) (xs : List α) (i : Nat) :
    (unionWith f xs).testBit i = true ↔ ∃ a ∈ xs, (f a).testBit i = true := by
  induction xs with
  | nil => simp [unionWith]
  | cons a xs ih =>
    simp only [unionWith, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b,hb,h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, h⟩
    · rintro ⟨b, rfl | hb, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨b,hb,h⟩

def bits (indices : List Nat) : Nat := unionWith (fun i => 2 ^ i) indices

theorem bits_spec (xs : List Nat) (i : Nat) :
    (bits xs).testBit i = true ↔ i ∈ xs := by
  simp [bits, unionWith_bit, Nat.testBit_two_pow]

theorem subset_bit {a b i : Nat} (sub : a &&& b = a) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have h := congrArg (fun v : Nat => v.testBit i) sub
  simpa only [Nat.testBit_and, ha, Bool.true_and] using h

theorem separate_bit {a b i : Nat} (dis : a &&& b = 0) (ha : a.testBit i = true) :
    b.testBit i ≠ true := by
  intro hb
  have h := congrArg (fun v : Nat => v.testBit i) dis
  simpa [ha,hb] using h

/-- Compute the union and test that distinct entries have no common bit in one pass. -/
def scan {α : Type} (f : α → Nat) : List α → Nat × Bool
  | [] => (0,true)
  | a::as =>
    let rest := scan f as
    (f a ||| rest.1, rest.2 && decide (f a &&& rest.1 = 0))

theorem scan_union {α : Type} (f : α → Nat) (xs : List α) :
    (scan f xs).1 = unionWith f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [scan, unionWith, ih]

theorem scan_disjoint {α : Type} (f : α → Nat) (xs : List α) (ok : (scan f xs).2 = true) :
    ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ i, (f a).testBit i = true → (f b).testBit i ≠ true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change ((scan f xs).2 && decide (f x &&& (scan f xs).1 = 0)) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, scan_union] at ok
    have separate {a : α} (ha : a ∈ xs) {i : Nat} (hx : (f x).testBit i = true)
        (h : (f a).testBit i = true) : False :=
      separate_bit ok.2 hx ((unionWith_bit f xs i).2 ⟨a,ha,h⟩)
    intro a ha b hb ne i hi hj
    rcases List.mem_cons.mp ha with ax | aTail
    · rcases List.mem_cons.mp hb with bx | bTail
      · exact ne (ax.trans bx.symm)
      · exact separate bTail (by simpa only [ax] using hi) hj
    · rcases List.mem_cons.mp hb with bx | bTail
      · exact separate aTail (by simpa only [bx] using hj) hi
      · exact ih ok.1 a aTail b bTail ne i hi hj

#print axioms scan_disjoint
end EFL11.MaskCore
