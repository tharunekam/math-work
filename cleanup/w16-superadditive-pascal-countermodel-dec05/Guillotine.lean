import Mathlib.Tactic

namespace RamseyGuillotine

/-- The two exact concatenation lower inequalities in shifted coordinates. -/
def SeparatelySuperadditive (W : ℕ → ℕ → ℕ) : Prop :=
  (∀ a b y, W a y + W b y ≤ W (a + b) y) ∧
  (∀ x a b, W x a + W x b ≤ W x (a + b))

/-- Each positive rectangle has an optimal one-leaf or first-cut description. -/
def OptimalCut (V W : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, 0 < x → 0 < y →
    W x y ≤ V x y ∨
    (∃ a b, 0 < a ∧ 0 < b ∧ a + b = x ∧ W x y = W a y + W b y) ∨
    (∃ a b, 0 < a ∧ 0 < b ∧ a + b = y ∧ W x y = W x a + W x b)

def Pascal (V : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y, 0 < x → 0 < y → V x y ≤ V (x - 1) y + V x (y - 1) + 1

theorem monotone_first {W : ℕ → ℕ → ℕ} (h : SeparatelySuperadditive W)
    (y : ℕ) : Monotone (fun x => W x y) := by
  intro a x hax
  have hs := h.1 a (x - a) y
  rw [show a + (x - a) = x by omega] at hs
  change W a y ≤ W x y
  omega

theorem monotone_second {W : ℕ → ℕ → ℕ} (h : SeparatelySuperadditive W)
    (x : ℕ) : Monotone (W x) := by
  intro a y hay
  have hs := h.2 x a (y - a)
  rw [show a + (y - a) = y by omega] at hs
  omega

/-- The Pascal inequality survives closure under both coordinate cuts.
Only one child needs the induction hypothesis; this avoids a second +1. -/
theorem pascal_of_optimalCut {V W : ℕ → ℕ → ℕ}
    (hv : Pascal V) (hVW : ∀ x y, V x y ≤ W x y)
    (hs : SeparatelySuperadditive W) (hc : OptimalCut V W) : Pascal W := by
  have aux : ∀ n x y : ℕ, x + y ≤ n → 0 < x → 0 < y →
      W x y ≤ W (x - 1) y + W x (y - 1) + 1 := by
    intro n
    induction n with
    | zero =>
      intro x y hn hx hy
      omega
    | succ n ih =>
      intro x y hn hx hy
      rcases hc x y hx hy with h | ⟨a,b,ha,hb,hab,he⟩ | ⟨a,b,ha,hb,hab,he⟩
      · have h0 := hv x y hx hy
        have h1 := hVW (x - 1) y
        have h2 := hVW x (y - 1)
        omega
      · have h0 := ih a y (by omega) ha hy
        have h1 := hs.1 (a - 1) b y
        rw [show a - 1 + b = x - 1 by omega] at h1
        have h2 : W a (y - 1) ≤ W x (y - 1) :=
          monotone_first hs (y - 1) (show a ≤ x by omega)
        omega
      · have h0 := ih x a (by omega) hx ha
        have h1 := hs.2 x (a - 1) b
        rw [show a - 1 + b = y - 1 by omega] at h1
        have h2 := monotone_second hs (x - 1) (show a ≤ y by omega)
        omega
  intro x y hx hy
  exact aux (x + y) x y (le_refl _) hx hy

/-- An exact strip of a superadditive reference array survives arbitrary
guillotine cuts, including every finite width and either zero axis. -/
theorem strip_of_optimalCut {A V W : ℕ → ℕ → ℕ} (M : ℕ)
    (hA : SeparatelySuperadditive A) (hc : OptimalCut V W)
    (hVW : ∀ x y, V x y ≤ W x y)
    (haxis : ∀ x y, x = 0 ∨ y = 0 → W x y ≤ A x y)
    (hstrip : ∀ x y, x ≤ M ∨ y ≤ M → V x y = A x y) :
    ∀ x y, x ≤ M ∨ y ≤ M → W x y = A x y := by
  have aux : ∀ n x y : ℕ, x + y ≤ n → x ≤ M ∨ y ≤ M → W x y ≤ A x y := by
    intro n
    induction n with
    | zero =>
      intro x y hn _
      exact haxis x y (Or.inl (by omega))
    | succ n ih =>
      intro x y hn hxy
      by_cases hx : x = 0
      · exact haxis x y (Or.inl hx)
      by_cases hy : y = 0
      · exact haxis x y (Or.inr hy)
      rcases hc x y (by omega) (by omega) with h | ⟨a,b,ha,hb,hab,he⟩ | ⟨a,b,ha,hb,hab,he⟩
      · exact h.trans_eq (hstrip x y hxy)
      · have ha' : a ≤ M ∨ y ≤ M := by
          rcases hxy with h | h
          · exact Or.inl (by omega)
          · exact Or.inr h
        have hb' : b ≤ M ∨ y ≤ M := by
          rcases hxy with h | h
          · exact Or.inl (by omega)
          · exact Or.inr h
        have h1 := ih a y (by omega) ha'
        have h2 := ih b y (by omega) hb'
        have h3 := hA.1 a b y
        rw [hab] at h3
        omega
      · have ha' : x ≤ M ∨ a ≤ M := by
          rcases hxy with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        have hb' : x ≤ M ∨ b ≤ M := by
          rcases hxy with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        have h1 := ih x a (by omega) ha'
        have h2 := ih x b (by omega) hb'
        have h3 := hA.2 x a b
        rw [hab] at h3
        omega
  intro x y hxy
  exact le_antisymm (aux (x+y) x y (le_refl _) hxy) (by
    rw [← hstrip x y hxy]
    exact hVW x y)

/-- The finite guillotine optimum has only a polynomial multiplicative loss.
This induction needs no analytic limit or Ramsey-specific axiom. -/
theorem area_bound {V W : ℕ → ℕ → ℕ}
    (hc : OptimalCut V W) (haxis : ∀ x y, x = 0 ∨ y = 0 → W x y = 0)
    (hmx : ∀ y, Monotone (fun x => V x y)) (hmy : ∀ x, Monotone (V x)) :
    ∀ x y, W x y ≤ x * y * V x y := by
  have aux : ∀ n x y : ℕ, x + y ≤ n → W x y ≤ x * y * V x y := by
    intro n
    induction n with
    | zero =>
      intro x y hn
      rw [haxis x y (Or.inl (by omega))]
      exact Nat.zero_le _
    | succ n ih =>
      intro x y hn
      by_cases hx : x = 0
      · rw [haxis x y (Or.inl hx)]
        exact Nat.zero_le _
      by_cases hy : y = 0
      · rw [haxis x y (Or.inr hy)]
        exact Nat.zero_le _
      rcases hc x y (by omega) (by omega) with h | ⟨a,b,ha,hb,hab,he⟩ | ⟨a,b,ha,hb,hab,he⟩
      · have hp : 1 ≤ x * y := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hx hy)
        calc
          W x y ≤ V x y := h
          _ = 1 * V x y := (one_mul _).symm
          _ ≤ x * y * V x y := Nat.mul_le_mul_right _ hp
      · have h1 := (ih a y (by omega)).trans
          (Nat.mul_le_mul_left (a*y) (hmx y (show a ≤ x by omega)))
        have h2 := (ih b y (by omega)).trans
          (Nat.mul_le_mul_left (b*y) (hmx y (show b ≤ x by omega)))
        calc
          W x y = W a y + W b y := he
          _ ≤ a * y * V x y + b * y * V x y := Nat.add_le_add h1 h2
          _ = (a + b) * y * V x y := by ring
          _ = x * y * V x y := by rw [hab]
      · have h1 := (ih x a (by omega)).trans
          (Nat.mul_le_mul_left (x*a) (hmy x (show a ≤ y by omega)))
        have h2 := (ih x b (by omega)).trans
          (Nat.mul_le_mul_left (x*b) (hmy x (show b ≤ y by omega)))
        calc
          W x y = W x a + W x b := he
          _ ≤ x * a * V x y + x * b * V x y := Nat.add_le_add h1 h2
          _ = x * (a + b) * V x y := by ring
          _ = x * y * V x y := by rw [hab]
  intro x y
  exact aux (x+y) x y (le_refl _)

#print axioms monotone_first
#print axioms monotone_second
#print axioms pascal_of_optimalCut
#print axioms strip_of_optimalCut
#print axioms area_bound

end RamseyGuillotine
