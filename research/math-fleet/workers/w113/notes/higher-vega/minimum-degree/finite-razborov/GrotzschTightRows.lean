import Mathlib.Tactic

/-! Exact row and mass classification for the 11 marked sites in the original Jin lemma. -/

namespace W113.JinEndpoint

set_option maxHeartbeats 0
set_option maxRecDepth 30000

def templateRow : Fin 11 → ℕ := ![594, 165, 330, 660, 297, 1042, 1029, 1034, 1044, 1033, 992]
def weight : Fin 11 → ℕ := ![3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 4]
def adjacent (i j : Fin 11) : Bool := (templateRow i).testBit j.val

def profile (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Fin 11 → Bool := ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]

def valid (r : Fin 11 → Bool) : Prop :=
  (!(r 0 && r 1)) = true ∧
  (!(r 1 && r 2)) = true ∧
  (!(r 2 && r 3)) = true ∧
  (!(r 3 && r 4)) = true ∧
  (!(r 4 && r 0)) = true ∧
  (!(r 5 && r 1)) = true ∧
  (!(r 5 && r 4)) = true ∧
  (!(r 10 && r 5)) = true ∧
  (!(r 6 && r 2)) = true ∧
  (!(r 6 && r 0)) = true ∧
  (!(r 10 && r 6)) = true ∧
  (!(r 7 && r 3)) = true ∧
  (!(r 7 && r 1)) = true ∧
  (!(r 10 && r 7)) = true ∧
  (!(r 8 && r 4)) = true ∧
  (!(r 8 && r 2)) = true ∧
  (!(r 10 && r 8)) = true ∧
  (!(r 9 && r 0)) = true ∧
  (!(r 9 && r 3)) = true ∧
  (!(r 10 && r 9)) = true

instance (r : Fin 11 → Bool) : Decidable (valid r) := by
  unfold valid
  infer_instance

def score (r : Fin 11 → Bool) : ℕ :=
  3 * ((r 0).toNat + (r 1).toNat + (r 2).toNat + (r 3).toNat + (r 4).toNat) +
  2 * ((r 5).toNat + (r 6).toNat + (r 7).toNat + (r 8).toNat + (r 9).toNat) + 4 * (r 10).toNat

def code (r : Fin 11 → Bool) : ℕ :=
  1 * (r 0).toNat + 2 * (r 1).toNat + 4 * (r 2).toNat + 8 * (r 3).toNat + 16 * (r 4).toNat + 32 * (r 5).toNat + 64 * (r 6).toNat + 128 * (r 7).toNat + 256 * (r 8).toNat + 512 * (r 9).toNat + 1024 * (r 10).toNat

def typeOf (r : Fin 11 → Bool) : Fin 11 :=
  match code r with
  | 594 => 0
  | 165 => 1
  | 330 => 2
  | 660 => 3
  | 297 => 4
  | 1042 => 5
  | 1029 => 6
  | 1034 => 7
  | 1044 => 8
  | 1033 => 9
  | 992 => 10
  | _ => 0

def classified (r : Fin 11 → Bool) : Prop :=
  valid r → score r = 10 → ∀ j : Fin 11, r j = adjacent (typeOf r) j

instance (r : Fin 11 → Bool) : Decidable (classified r) := by
  unfold classified
  infer_instance

private theorem block0 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile false false false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block1 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile false false false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block2 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile false false true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block3 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile false false true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block4 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile false true false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block5 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile false true false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block6 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile false true true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block7 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile false true true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block8 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile true false false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block9 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile true false false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block10 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile true false true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block11 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile true false true true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block12 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile true true false false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block13 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile true true false true b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block14 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile true true true false b4 b5 b6 b7 b8 b9 b10) := by decide

private theorem block15 : ∀ b4 b5 b6 b7 b8 b9 b10 : Bool,
    classified (profile true true true true b4 b5 b6 b7 b8 b9 b10) := by decide

theorem classify_profile (r : Fin 11 → Bool) (hv : valid r) (hs : score r = 10) :
    ∀ j : Fin 11, r j = adjacent (typeOf r) j := by
  have hall : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool, classified (profile b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10) := by
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
  have hp : profile (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10) = r := by
    funext i
    fin_cases i <;> rfl
  have h := hall (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9) (r 10)
  rw [hp] at h
  exact h hv hs

theorem disjoint_iff_adjacent : ∀ i j : Fin 11,
    (∀ k : Fin 11, ¬ (adjacent i k = true ∧ adjacent j k = true)) ↔
      adjacent i j = true := by decide

/-- The entries are the eleven exact marked degrees after partition by type. -/
def totals (m : Fin 11 → ℚ) : Fin 11 → ℚ := ![
  m 1 + m 4 + m 6 + m 9,
  m 0 + m 2 + m 5 + m 7,
  m 1 + m 3 + m 6 + m 8,
  m 2 + m 4 + m 7 + m 9,
  m 0 + m 3 + m 5 + m 8,
  m 1 + m 4 + m 10,
  m 0 + m 2 + m 10,
  m 1 + m 3 + m 10,
  m 2 + m 4 + m 10,
  m 0 + m 3 + m 10,
  m 5 + m 6 + m 7 + m 8 + m 9]

theorem recover_masses (n : ℚ) (m : Fin 11 → ℚ)
    (h : ∀ j : Fin 11, 29 * totals m j = 10 * n) :
    ∀ i : Fin 11, 29 * m i = (weight i : ℚ) * n := by
  have h0 : 29 * (m 1 + m 4 + m 6 + m 9) = 10 * n := h 0
  have h1 : 29 * (m 0 + m 2 + m 5 + m 7) = 10 * n := h 1
  have h2 : 29 * (m 1 + m 3 + m 6 + m 8) = 10 * n := h 2
  have h3 : 29 * (m 2 + m 4 + m 7 + m 9) = 10 * n := h 3
  have h4 : 29 * (m 0 + m 3 + m 5 + m 8) = 10 * n := h 4
  have h5 : 29 * (m 1 + m 4 + m 10) = 10 * n := h 5
  have h6 : 29 * (m 0 + m 2 + m 10) = 10 * n := h 6
  have h7 : 29 * (m 1 + m 3 + m 10) = 10 * n := h 7
  have h8 : 29 * (m 2 + m 4 + m 10) = 10 * n := h 8
  have h9 : 29 * (m 0 + m 3 + m 10) = 10 * n := h 9
  have h10 : 29 * (m 5 + m 6 + m 7 + m 8 + m 9) = 10 * n := h 10
  intro i
  fin_cases i
  · change 29 * m 0 = 3 * n
    linear_combination (1 / 10 : ℚ) * h0 + (1 / 10 : ℚ) * h1 + (1 / 10 : ℚ) * h2 + (1 / 10 : ℚ) * h3 + (1 / 10 : ℚ) * h4 + (4 / 10 : ℚ) * h5 + (4 / 10 : ℚ) * h6 - (6 / 10 : ℚ) * h7 - (6 / 10 : ℚ) * h8 + (4 / 10 : ℚ) * h9 - (2 / 10 : ℚ) * h10
  · change 29 * m 1 = 3 * n
    linear_combination (1 / 10 : ℚ) * h0 + (1 / 10 : ℚ) * h1 + (1 / 10 : ℚ) * h2 + (1 / 10 : ℚ) * h3 + (1 / 10 : ℚ) * h4 + (4 / 10 : ℚ) * h5 + (4 / 10 : ℚ) * h6 + (4 / 10 : ℚ) * h7 - (6 / 10 : ℚ) * h8 - (6 / 10 : ℚ) * h9 - (2 / 10 : ℚ) * h10
  · change 29 * m 2 = 3 * n
    linear_combination (1 / 10 : ℚ) * h0 + (1 / 10 : ℚ) * h1 + (1 / 10 : ℚ) * h2 + (1 / 10 : ℚ) * h3 + (1 / 10 : ℚ) * h4 - (6 / 10 : ℚ) * h5 + (4 / 10 : ℚ) * h6 + (4 / 10 : ℚ) * h7 + (4 / 10 : ℚ) * h8 - (6 / 10 : ℚ) * h9 - (2 / 10 : ℚ) * h10
  · change 29 * m 3 = 3 * n
    linear_combination (1 / 10 : ℚ) * h0 + (1 / 10 : ℚ) * h1 + (1 / 10 : ℚ) * h2 + (1 / 10 : ℚ) * h3 + (1 / 10 : ℚ) * h4 - (6 / 10 : ℚ) * h5 - (6 / 10 : ℚ) * h6 + (4 / 10 : ℚ) * h7 + (4 / 10 : ℚ) * h8 + (4 / 10 : ℚ) * h9 - (2 / 10 : ℚ) * h10
  · change 29 * m 4 = 3 * n
    linear_combination (1 / 10 : ℚ) * h0 + (1 / 10 : ℚ) * h1 + (1 / 10 : ℚ) * h2 + (1 / 10 : ℚ) * h3 + (1 / 10 : ℚ) * h4 + (4 / 10 : ℚ) * h5 - (6 / 10 : ℚ) * h6 - (6 / 10 : ℚ) * h7 + (4 / 10 : ℚ) * h8 + (4 / 10 : ℚ) * h9 - (2 / 10 : ℚ) * h10
  · change 29 * m 5 = 2 * n
    linear_combination (4 / 10 : ℚ) * h0 + (4 / 10 : ℚ) * h1 - (6 / 10 : ℚ) * h2 - (6 / 10 : ℚ) * h3 + (4 / 10 : ℚ) * h4 - (4 / 10 : ℚ) * h5 - (4 / 10 : ℚ) * h6 + (6 / 10 : ℚ) * h7 + (6 / 10 : ℚ) * h8 - (4 / 10 : ℚ) * h9 + (2 / 10 : ℚ) * h10
  · change 29 * m 6 = 2 * n
    linear_combination (4 / 10 : ℚ) * h0 + (4 / 10 : ℚ) * h1 + (4 / 10 : ℚ) * h2 - (6 / 10 : ℚ) * h3 - (6 / 10 : ℚ) * h4 - (4 / 10 : ℚ) * h5 - (4 / 10 : ℚ) * h6 - (4 / 10 : ℚ) * h7 + (6 / 10 : ℚ) * h8 + (6 / 10 : ℚ) * h9 + (2 / 10 : ℚ) * h10
  · change 29 * m 7 = 2 * n
    linear_combination -(6 / 10 : ℚ) * h0 + (4 / 10 : ℚ) * h1 + (4 / 10 : ℚ) * h2 + (4 / 10 : ℚ) * h3 - (6 / 10 : ℚ) * h4 + (6 / 10 : ℚ) * h5 - (4 / 10 : ℚ) * h6 - (4 / 10 : ℚ) * h7 - (4 / 10 : ℚ) * h8 + (6 / 10 : ℚ) * h9 + (2 / 10 : ℚ) * h10
  · change 29 * m 8 = 2 * n
    linear_combination -(6 / 10 : ℚ) * h0 - (6 / 10 : ℚ) * h1 + (4 / 10 : ℚ) * h2 + (4 / 10 : ℚ) * h3 + (4 / 10 : ℚ) * h4 + (6 / 10 : ℚ) * h5 + (6 / 10 : ℚ) * h6 - (4 / 10 : ℚ) * h7 - (4 / 10 : ℚ) * h8 - (4 / 10 : ℚ) * h9 + (2 / 10 : ℚ) * h10
  · change 29 * m 9 = 2 * n
    linear_combination (4 / 10 : ℚ) * h0 - (6 / 10 : ℚ) * h1 - (6 / 10 : ℚ) * h2 + (4 / 10 : ℚ) * h3 + (4 / 10 : ℚ) * h4 - (4 / 10 : ℚ) * h5 + (6 / 10 : ℚ) * h6 + (6 / 10 : ℚ) * h7 - (4 / 10 : ℚ) * h8 - (4 / 10 : ℚ) * h9 + (2 / 10 : ℚ) * h10
  · change 29 * m 10 = 4 * n
    linear_combination -(2 / 10 : ℚ) * h0 - (2 / 10 : ℚ) * h1 - (2 / 10 : ℚ) * h2 - (2 / 10 : ℚ) * h3 - (2 / 10 : ℚ) * h4 + (2 / 10 : ℚ) * h5 + (2 / 10 : ℚ) * h6 + (2 / 10 : ℚ) * h7 + (2 / 10 : ℚ) * h8 + (2 / 10 : ℚ) * h9 + (4 / 10 : ℚ) * h10

theorem integral_witness (s edges : ℕ)
    (h : edges ≤ 12 * s^2 + 6 * s * (s / 2)) :
    2 * (14 * s + s / 2) + 1 ≥ 29 * s ∧
      841 * edges ≤ 15 * (29 * s)^2 := by
  constructor
  · omega
  · have hp : 2 * (s / 2) ≤ s := by omega
    have hm := Nat.mul_le_mul_left (3 * s) hp
    nlinarith

#print axioms classify_profile
#print axioms disjoint_iff_adjacent
#print axioms recover_masses
#print axioms integral_witness

end W113.JinEndpoint
