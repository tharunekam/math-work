module

public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Erdos41.DigitProjections

abbrev Point := ℕ × ℕ

inductive Direction | first | diagonal | steep | middle
  deriving DecidableEq

def project : Direction → Point → ℕ
  | .first, p => p.1
  | .diagonal, p => p.1 + p.2
  | .steep, p => p.1 + 3*p.2
  | .middle, p => 2*p.1 + 3*p.2

theorem two_directions {d e : Direction} (hne : d ≠ e) {p q : Point}
    (hd : project d p = project d q) (he : project e p = project e q) : p = q := by
  apply Prod.ext <;> cases d <;> cases e <;> simp_all [project] <;> omega

private theorem matches_three {p a b c : Point}
    (h : ∀ d, project d p = project d a ∨ project d p = project d b ∨
               project d p = project d c) : p = a ∨ p = b ∨ p = c := by
  have h₁ := h .first
  have h₂ := h .diagonal
  have h₃ := h .steep
  have h₄ := h .middle
  rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ | h₃ <;> rcases h₄ with h₄ | h₄ | h₄ <;>
    first
    | exact Or.inl (two_directions (d := .first) (e := .diagonal) (by decide) (by assumption) (by assumption))
    | exact Or.inl (two_directions (d := .first) (e := .steep) (by decide) (by assumption) (by assumption))
    | exact Or.inl (two_directions (d := .first) (e := .middle) (by decide) (by assumption) (by assumption))
    | exact Or.inl (two_directions (d := .diagonal) (e := .steep) (by decide) (by assumption) (by assumption))
    | exact Or.inl (two_directions (d := .diagonal) (e := .middle) (by decide) (by assumption) (by assumption))
    | exact Or.inl (two_directions (d := .steep) (e := .middle) (by decide) (by assumption) (by assumption))
    | exact Or.inr (Or.inl (two_directions (d := .first) (e := .diagonal) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inl (two_directions (d := .first) (e := .steep) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inl (two_directions (d := .first) (e := .middle) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inl (two_directions (d := .diagonal) (e := .steep) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inl (two_directions (d := .diagonal) (e := .middle) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inl (two_directions (d := .steep) (e := .middle) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inr (two_directions (d := .first) (e := .diagonal) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inr (two_directions (d := .first) (e := .steep) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inr (two_directions (d := .first) (e := .middle) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inr (two_directions (d := .diagonal) (e := .steep) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inr (two_directions (d := .diagonal) (e := .middle) (by decide) (by assumption) (by assumption)))
    | exact Or.inr (Or.inr (two_directions (d := .steep) (e := .middle) (by decide) (by assumption) (by assumption)))

private theorem mem_of_projections {p : Point} (r : List Point)
    (hr : r.length ≤ 3) (h : ∀ d, project d p ∈ r.map (project d)) : p ∈ r := by
  cases r with
  | nil => simpa using h .first
  | cons a r =>
    cases r with
    | nil =>
      have h' : p = a := two_directions (d := .first) (e := .diagonal) (by decide)
        (by simpa using h .first) (by simpa using h .diagonal)
      simp [h']
    | cons b r =>
      cases r with
      | nil =>
        have hh := matches_three (p := p) (a := a) (b := b) (c := b)
          (fun d => by simpa using h d)
        simpa using hh
      | cons c tail =>
        cases tail with
        | cons e tail => simp at hr
        | nil =>
          have hh := matches_three (p := p) (a := a) (b := b) (c := c)
            (fun d => by simpa using h d)
          simpa using hh

/-- Four tagged digit histograms recover the whole multiset of up to three
parameter pairs, including repeated pairs. -/
theorem reconstruct (l r : List Point) (hr : r.length ≤ 3)
    (h : ∀ d, (l.map (project d)).Perm (r.map (project d))) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have H := (h .first).length_eq
    have : r = [] := by simpa using H.symm
    simp [this]
  | cons p l ih =>
    have hp := mem_of_projections r hr (p := p) (fun d =>
      (h d).mem_iff.mp (by simp))
    have hp' := List.perm_cons_erase hp
    have hr' : (r.erase p).length ≤ 3 := by
      have H := hp'.length_eq
      simp only [List.length_cons] at H
      omega
    have hk : ∀ d, (l.map (project d)).Perm ((r.erase p).map (project d)) := by
      intro d
      exact ((h d).trans (hp'.map (project d))).cons_inv
    exact ((ih _ hr' hk).cons p).trans hp'.symm

end Erdos41.DigitProjections
