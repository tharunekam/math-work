prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.List.Count

namespace Erdos101.FourGrid

/-- A coordinate of an ordered four-term progression in the side-four grid. -/
inductive Symbol where
  | zero | one | two | three | forward | backward
deriving DecidableEq

def Symbol.value : Symbol → Nat → Nat
  | .zero, _ => 0
  | .one, _ => 1
  | .two, _ => 2
  | .three, _ => 3
  | .forward, i => i
  | .backward, i => 3 - i

/-- Every bounded four-term integer progression is constant or exhausts the alphabet. -/
theorem coordinate_rigidity (a b c d : Nat) (ha : a < 4) (hb : b < 4)
    (hc : c < 4) (hd : d < 4) (habc : a + c = 2 * b) (hbcd : b + d = 2 * c) :
    (a = b ∧ b = c ∧ c = d) ∨
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨
    (a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 0) := by
  by_cases h : a < b
  · exact Or.inr <| Or.inl ⟨by omega, by omega, by omega, by omega⟩
  · by_cases k : b < a
    · exact Or.inr <| Or.inr ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega, by omega⟩

theorem symbol_of_coordinate (a b c d : Nat) (ha : a < 4) (hb : b < 4)
    (hc : c < 4) (hd : d < 4) (habc : a + c = 2 * b) (hbcd : b + d = 2 * c) :
    ∃ s : Symbol, s.value 0 = a ∧ s.value 1 = b ∧ s.value 2 = c ∧ s.value 3 = d := by
  rcases coordinate_rigidity a b c d ha hb hc hd habc hbcd with h | h | h
  · obtain ⟨h₁, h₂, h₃⟩ := h
    subst b
    subst c
    subst d
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨.zero, rfl, rfl, rfl, rfl⟩
    · exact ⟨.one, rfl, rfl, rfl, rfl⟩
    · exact ⟨.two, rfl, rfl, rfl, rfl⟩
    · exact ⟨.three, rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨.forward, rfl, rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨.backward, rfl, rfl, rfl, rfl⟩

/-- Endpoints alone determine each coordinate symbol. -/
theorem symbol_unique (s t : Symbol) (h₀ : s.value 0 = t.value 0)
    (h₃ : s.value 3 = t.value 3) : s = t := by
  cases s <;> cases t <;> simp_all [Symbol.value]

def allPatterns : Nat → List (List Symbol)
  | 0 => [[]]
  | d + 1 =>
    let p := allPatterns d
    p.map (.zero :: ·) ++ p.map (.one :: ·) ++ p.map (.two :: ·) ++
    p.map (.three :: ·) ++ p.map (.forward :: ·) ++ p.map (.backward :: ·)

/-- The first moving coordinate is forward. Constants-only words encode points. -/
def linePatterns : Nat → List (List Symbol)
  | 0 => []
  | d + 1 =>
    let p := linePatterns d
    p.map (.zero :: ·) ++ p.map (.one :: ·) ++ p.map (.two :: ·) ++
    p.map (.three :: ·) ++ (allPatterns d).map (.forward :: ·)

theorem all_length (d : Nat) : (allPatterns d).length = 6 ^ d := by
  induction d with
  | zero => rfl
  | succ d hi =>
    simp only [allPatterns, List.length_append, List.length_map, hi, Nat.pow_succ]
    omega

theorem four_grid_count (d : Nat) :
    2 * (linePatterns d).length + 4 ^ d = 6 ^ d := by
  induction d with
  | zero => rfl
  | succ d hi =>
    simp only [linePatterns, List.length_append, List.length_map, all_length, Nat.pow_succ]
    omega

private theorem count_tag (p : List (List Symbol)) (s t : Symbol) (w : List Symbol) :
    ((p.map (s :: ·)).count (t :: w)) = if t = s then p.count w else 0 := by
  induction p with
  | nil => simp
  | cons v p ih =>
    by_cases h : t = s
    · subst t; by_cases k : v = w
      · subst v; simp [ih]
      · simp [ih, k]
    · have k : s ≠ t := Ne.symm h
      simp [ih, h, k]

private theorem count_empty (p : List (List Symbol)) (s : Symbol) :
    ((p.map (s :: ·)).count []) = 0 := by
  induction p with
  | nil => rfl
  | cons v p ih => simp [ih]

def canonical : List Symbol → Bool
  | [] => false
  | .forward :: _ => true
  | .backward :: _ => false
  | _ :: w => canonical w

theorem all_multiplicity (d : Nat) (w : List Symbol) :
    (allPatterns d).count w = if w.length = d then 1 else 0 := by
  induction d generalizing w with
  | zero => cases w <;> simp [allPatterns]
  | succ d ih =>
    cases w with
    | nil => simp [allPatterns, count_empty]
    | cons t w => cases t <;> simp [allPatterns, count_tag, ih, Nat.succ.injEq]

theorem line_multiplicity (d : Nat) (w : List Symbol) :
    (linePatterns d).count w = if w.length = d ∧ canonical w then 1 else 0 := by
  induction d generalizing w with
  | zero => cases w <;> simp [linePatterns, canonical]
  | succ d ih =>
    cases w with
    | nil => simp [linePatterns, count_empty, canonical]
    | cons t w => cases t <;> simp [linePatterns, count_tag, canonical, ih, all_multiplicity, Nat.succ.injEq]

#print axioms all_multiplicity
#print axioms line_multiplicity
#print axioms coordinate_rigidity
#print axioms symbol_of_coordinate
#print axioms symbol_unique
#print axioms four_grid_count

end Erdos101.FourGrid
