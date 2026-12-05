module
public import Init
public section

namespace Erdos132.DirectionIncidence

/-- For each direction, its parallel lines partition the sites.
Two different sites determine a unique direction. -/
structure Directions (α κ : Type) where
  line : κ → α → α → Prop
  direction : α → α → κ
  refl : ∀ d x, line d x x
  symm : ∀ {d x y}, line d x y → line d y x
  trans : ∀ {d x y z}, line d x y → line d y z → line d x z
  unique : ∀ {d e x y}, x ≠ y → line d x y → line e x y → d = e
  incident : ∀ x y, line (direction x y) x y

namespace Directions

variable {α κ : Type} (I : Directions α κ)

/-- An injection of all sites into ordered pairs of directions other than the
direction through p and q. Points on that line use the diagonal. The third pin
distinguishes them. All other sites use off-diagonal pairs. -/
theorem inject_into_direction_pairs (p q r : α) (distinct : p ≠ q)
    (outside : ¬ I.line (I.direction p q) p r) :
    ∃ f : α → {d : κ // d ≠ I.direction p q} × {d : κ // d ≠ I.direction p q},
      ∀ x y, f x = f y → x = y := by
  classical
  let δ := I.direction p q
  let onLine (x : α) := I.line δ p x
  have diagonal (x : α) (hx : onLine x) : I.direction r x ≠ δ := by
    intro same
    have hrx : I.line δ r x := same ▸ I.incident r x
    exact outside (I.trans hx (I.symm hrx))
  have leftOff (x : α) (hx : ¬ onLine x) : I.direction p x ≠ δ := by
    intro same
    have hpx : I.line δ p x := same ▸ I.incident p x
    exact hx hpx
  have rightOff (x : α) (hx : ¬ onLine x) : I.direction q x ≠ δ := by
    intro same
    have hqx : I.line δ q x := same ▸ I.incident q x
    exact hx (I.trans (I.incident p q) hqx)
  have unequal (x : α) (hx : ¬ onLine x) : I.direction p x ≠ I.direction q x := by
    intro same
    have hqx : I.line (I.direction p x) q x := same.symm ▸ I.incident q x
    have hpq := I.trans (I.incident p x) (I.symm hqx)
    exact leftOff x hx (I.unique distinct hpq (I.incident p q))
  let code (x : α) : κ × κ :=
    if onLine x then (I.direction r x, I.direction r x) else (I.direction p x, I.direction q x)
  have avoids (x : α) : (code x).1 ≠ δ ∧ (code x).2 ≠ δ := by
    by_cases hx : onLine x
    · simpa only [code, if_pos hx] using And.intro (diagonal x hx) (diagonal x hx)
    · simpa only [code, if_neg hx] using And.intro (leftOff x hx) (rightOff x hx)
  have inject (x y : α) (h : code x = code y) : x = y := by
    have first := congrArg Prod.fst h
    have second := congrArg Prod.snd h
    by_cases hx : onLine x <;> by_cases hy : onLine y
    · simp only [code, if_pos hx, if_pos hy] at first
      by_cases eq : x = y
      · exact eq
      · have hry : I.line (I.direction r x) r y := first.symm ▸ I.incident r y
        have onBoth := I.trans (I.symm (I.incident r x)) hry
        exact False.elim (diagonal x hx (I.unique eq onBoth (I.trans (I.symm hx) hy)))
    · simp only [code, if_pos hx, if_neg hy] at first second
      exact False.elim (unequal y hy (first.symm.trans second))
    · simp only [code, if_neg hx, if_pos hy] at first second
      exact False.elim (unequal x hx (first.trans second.symm))
    · simp only [code, if_neg hx, if_neg hy] at first second
      by_cases eq : x = y
      · exact eq
      · have hpy : I.line (I.direction p x) p y := first.symm ▸ I.incident p y
        have hqy : I.line (I.direction q x) q y := second.symm ▸ I.incident q y
        have h₁ := I.trans (I.symm (I.incident p x)) hpy
        have h₂ := I.trans (I.symm (I.incident q x)) hqy
        exact False.elim (unequal x hx (I.unique eq h₁ h₂))
  let f (x : α) : {d : κ // d ≠ δ} × {d : κ // d ≠ δ} :=
    (⟨(code x).1, (avoids x).1⟩, ⟨(code x).2, (avoids x).2⟩)
  refine ⟨f, ?_⟩
  intro x y h
  apply inject x y
  exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)

end Directions
end Erdos132.DirectionIncidence

#print axioms Erdos132.DirectionIncidence.Directions.inject_into_direction_pairs
