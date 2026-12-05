module

public import Init

@[expose] public section

namespace Erdos41.DigitProjections

abbrev Point := Nat × Nat

inductive Direction | first | diagonal | steep | middle
  deriving DecidableEq

def project : Direction → Point → Nat
  | .first, p => p.1
  | .diagonal, p => p.1 + p.2
  | .steep, p => p.1 + 3*p.2
  | .middle, p => 2*p.1 + 3*p.2

theorem two_directions {d e : Direction} (hne : d ≠ e) {p q : Point}
    (hd : project d p = project d q) (he : project e p = project e q) : p = q := by
  apply Prod.ext <;> cases d <;> cases e <;> simp_all [project] <;> omega

private theorem pigeonhole_three : ∀ a b c d : Fin 3,
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by decide

private theorem matches_three {p a b c : Point}
    (h : ∀ d, project d p = project d a ∨ project d p = project d b ∨
               project d p = project d c) : p = a ∨ p = b ∨ p = c := by
  let point (i : Fin 3) : Point := if i = 0 then a else if i = 1 then b else c
  have pick (d : Direction) : ∃ i, project d p = project d (point i) := by
    rcases h d with ha | hb | hc
    · exact ⟨0, by simpa [point] using ha⟩
    · exact ⟨1, by simpa [point] using hb⟩
    · exact ⟨2, by simpa [point] using hc⟩
  let idx (d : Direction) := (pick d).choose
  have matchAt (d : Direction) : project d p = project d (point (idx d)) := (pick d).choose_spec
  have hit (d e : Direction) (hne : d ≠ e) (heq : idx d = idx e) : p = a ∨ p = b ∨ p = c := by
    have H := two_directions hne (matchAt d) (by rw [heq]; exact matchAt e)
    dsimp [point] at H
    split at H
    · exact Or.inl H
    · split at H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr H)
  rcases pigeonhole_three (idx .first) (idx .diagonal) (idx .steep) (idx .middle) with h|h|h|h|h|h
  · exact hit .first .diagonal (by decide) h
  · exact hit .first .steep (by decide) h
  · exact hit .first .middle (by decide) h
  · exact hit .diagonal .steep (by decide) h
  · exact hit .diagonal .middle (by decide) h
  · exact hit .steep .middle (by decide) h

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

#print axioms reconstruct

end Erdos41.DigitProjections
