import InvariantSubdivisionKernel
import Mathlib.Tactic

namespace VegaInvariantSubdivision.Real
open VegaInvariantSubdivision

noncomputable section

def entry (v : Mass) (k : Fin 4) : ℝ := ((atIndex v k.val : Nat) : ℝ)

def orbitMass (v : Mass) : Nat := 4*v.a + 4*v.b + v.c + 4*v.d

def WellFormed (c : Cell) : Prop :=
  0 < c.den ∧ ∀ k : Nat, orbitMass (atIndex c.vertices k) = c.den

private theorem all_tabulated {α : Type} {P : α → Prop} (f : Nat → α)
    (h : ∀ k, P (f k)) : ∀ k, P (atIndex (tabulate f) k) := by
  intro k
  cases k with
  | zero => exact h 0
  | succ k =>
    cases k with
    | zero => exact h 1
    | succ k =>
      cases k with
      | zero => exact h 2
      | succ k => exact h 3

private theorem mass_add (v u : Mass) :
    orbitMass (tabulate (fun k => atIndex v k + atIndex u k)) = orbitMass v + orbitMass u := by
  simp [orbitMass,tabulate,atIndex]
  <;> omega

private theorem mass_double (v : Mass) :
    orbitMass (tabulate (fun k => 2 * atIndex v k)) = 2 * orbitMass v := by
  simp [orbitMass,tabulate,atIndex]
  <;> omega

theorem root_wellFormed : WellFormed root := by
  refine ⟨by decide, ?_⟩
  intro k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => rfl

theorem child_wellFormed (c : Cell) (i j r : Nat) (h : WellFormed c) :
    WellFormed (child c i j r) := by
  refine ⟨Nat.mul_pos (by decide : 0 < 2) h.1, ?_⟩
  change ∀ v, orbitMass (atIndex (tabulate (fun k => tabulate (fun t =>
    if k = r then atIndex (atIndex c.vertices i) t + atIndex (atIndex c.vertices j) t
    else 2 * atIndex (atIndex c.vertices k) t))) v) = 2*c.den
  refine all_tabulated (P := fun v : Mass => orbitMass v = 2*c.den)
    (fun k => tabulate (fun t =>
      if k = r then atIndex (atIndex c.vertices i) t + atIndex (atIndex c.vertices j) t
      else 2 * atIndex (atIndex c.vertices k) t)) ?_
  intro k
  by_cases hk : k = r
  · simp only [if_pos hk, mass_add, h.2 i, h.2 j] <;> omega
  · simp only [if_neg hk, mass_double, h.2 k]

/-- Homogeneous barycentric coordinates at a literal integer tetrahedron. -/
def Contains (c : Cell) (w : Fin 4 → ℝ) : Prop :=
  ∃ a b e f : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ e ∧ 0 ≤ f ∧ a+b+e+f=1 ∧
    ∀ k, (c.den : ℝ)*w k =
      a*entry c.vertices.a k + b*entry c.vertices.b k +
      e*entry c.vertices.c k + f*entry c.vertices.d k

private theorem split01 (c : Cell) (w : Fin 4 → ℝ) (h : Contains c w) :
    Contains (child c 0 1 0) w ∨ Contains (child c 0 1 1) w := by
  obtain ⟨a,b,e,f,ha,hb,he,hf,hm,hw⟩ := h
  by_cases hij : a ≤ b
  · left
    refine ⟨2*a, b-a, e, f, by linarith, by linarith, he, hf, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]
  · right
    refine ⟨a-b, 2*b, e, f, by linarith, by linarith, he, hf, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]

private theorem split02 (c : Cell) (w : Fin 4 → ℝ) (h : Contains c w) :
    Contains (child c 0 2 0) w ∨ Contains (child c 0 2 2) w := by
  obtain ⟨a,b,e,f,ha,hb,he,hf,hm,hw⟩ := h
  by_cases hij : a ≤ e
  · left
    refine ⟨2*a, b, e-a, f, by linarith, hb, by linarith, hf, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]
  · right
    refine ⟨a-e, b, 2*e, f, by linarith, hb, by linarith, hf, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]

private theorem split03 (c : Cell) (w : Fin 4 → ℝ) (h : Contains c w) :
    Contains (child c 0 3 0) w ∨ Contains (child c 0 3 3) w := by
  obtain ⟨a,b,e,f,ha,hb,he,hf,hm,hw⟩ := h
  by_cases hij : a ≤ f
  · left
    refine ⟨2*a, b, e, f-a, by linarith, hb, he, by linarith, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]
  · right
    refine ⟨a-f, b, e, 2*f, by linarith, hb, he, by linarith, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]

private theorem split12 (c : Cell) (w : Fin 4 → ℝ) (h : Contains c w) :
    Contains (child c 1 2 1) w ∨ Contains (child c 1 2 2) w := by
  obtain ⟨a,b,e,f,ha,hb,he,hf,hm,hw⟩ := h
  by_cases hij : b ≤ e
  · left
    refine ⟨a, 2*b, e-b, f, ha, by linarith, by linarith, hf, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]
  · right
    refine ⟨a, b-e, 2*e, f, ha, by linarith, by linarith, hf, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]

private theorem split13 (c : Cell) (w : Fin 4 → ℝ) (h : Contains c w) :
    Contains (child c 1 3 1) w ∨ Contains (child c 1 3 3) w := by
  obtain ⟨a,b,e,f,ha,hb,he,hf,hm,hw⟩ := h
  by_cases hij : b ≤ f
  · left
    refine ⟨a, 2*b, e, f-b, ha, by linarith, he, by linarith, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]
  · right
    refine ⟨a, b-f, e, 2*f, ha, by linarith, he, by linarith, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]

private theorem split23 (c : Cell) (w : Fin 4 → ℝ) (h : Contains c w) :
    Contains (child c 2 3 2) w ∨ Contains (child c 2 3 3) w := by
  obtain ⟨a,b,e,f,ha,hb,he,hf,hm,hw⟩ := h
  by_cases hij : e ≤ f
  · left
    refine ⟨a, b, 2*e, f-e, ha, hb, by linarith, by linarith, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]
  · right
    refine ⟨a, b, e-f, 2*f, ha, hb, by linarith, by linarith, by linarith, ?_⟩
    intro k
    have hk := hw k
    fin_cases k <;> simp [entry, child, tabulate, atIndex] at hk ⊢ <;> nlinarith only [hk]

theorem split_contains (c : Cell) (i j : Nat)
    (ord : Nat.ble (i+1) j = true) (bound : Nat.ble j 3 = true)
    (w : Fin 4 → ℝ) (h : Contains c w) :
    Contains (child c i j i) w ∨ Contains (child c i j j) w := by
  have h₁ : i+1 ≤ j := Nat.le_of_ble_eq_true ord
  have h₂ : j ≤ 3 := Nat.le_of_ble_eq_true bound
  have choices : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by omega
  rcases choices with h' | h' | h' | h' | h' | h' <;> rcases h' with ⟨rfl,rfl⟩
  · exact split01 c w h
  · exact split02 c w h
  · exact split03 c w h
  · exact split12 c w h
  · exact split13 c w h
  · exact split23 c w h

/-- Every real point of a covered cell reaches a verified original leaf. -/
theorem sound_of_leaf {P : (Fin 4 → ℝ) → Prop}
    (interpretLeaf : ∀ (c : Cell) (q : Choice), WellFormed c → verify c q = true →
      ∀ w, Contains c w → P w) {c : Cell} (h : Covered c) :
    WellFormed c → ∀ w, Contains c w → P w := by
  induction h with
  | leaf c q verified => intro wf; exact interpretLeaf c q wf verified
  | bisect c i j ord bound left right ihLeft ihRight =>
    intro wf w hw
    rcases split_contains c i j ord bound w hw with hL | hR
    · exact ihLeft (child_wellFormed c i j i wf) w hL
    · exact ihRight (child_wellFormed c i j j wf) w hR

/-- The root tetrahedron contains every normalized invariant original weighting. -/
theorem root_contains (w : Fin 4 → ℝ) (pos : ∀ k, 0 ≤ w k)
    (norm : 4*w 0+4*w 1+w 2+4*w 3=1) : Contains root w := by
  refine ⟨4*w 0, 4*w 1, w 2, 4*w 3, by linarith [pos 0], by linarith [pos 1],
    pos 2, by linarith [pos 3], norm, ?_⟩
  intro k
  fin_cases k <;> norm_num [root,entry,atIndex] <;> ring_nf <;> rfl

end
end VegaInvariantSubdivision.Real
#print axioms VegaInvariantSubdivision.Real.split_contains
#print axioms VegaInvariantSubdivision.Real.sound_of_leaf
#print axioms VegaInvariantSubdivision.Real.root_contains
