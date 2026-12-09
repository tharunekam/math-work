import Std

/-! Kempe color interchanges with lists of allowed colors at each vertex.
The graph relation may contain both orientations. Properness is asserted for
every ordered edge of the currently colored vertex set. -/
namespace E19KempeInterchange

universe u v
variable {V : Type u} {C : Type v} [DecidableEq C]

def exchange (a b x : C) : C := if x = a then b else if x = b then a else x

theorem exchange_twice (a b x : C) : exchange a b (exchange a b x) = x := by
  by_cases same : a = b
  · subst b
    by_cases h : x = a <;> simp [exchange,h]
  · by_cases xa : x = a
    · subst x
      simp [exchange,same,Ne.symm same]
    · by_cases xb : x = b
      · subst x
        simp [exchange,same,Ne.symm same]
      · simp [exchange,xa,xb]

theorem exchange_injective (a b : C) : Function.Injective (exchange a b) := by
  intro x y h
  have same := congrArg (exchange a b) h
  simpa only [exchange_twice] using same

def UsesPair (a b x : C) : Prop := x = a ∨ x = b

theorem outside_fixed {a b x : C} (outside : ¬ UsesPair a b x) : exchange a b x = x := by
  have h₁ : x ≠ a := fun h => outside (Or.inl h)
  have h₂ : x ≠ b := fun h => outside (Or.inr h)
  simp [exchange,h₁,h₂]

theorem stays_inside {a b x : C} (inside : UsesPair a b x) : UsesPair a b (exchange a b x) := by
  rcases inside with h | h
  · subst x
    exact Or.inr (by simp [exchange])
  · subst x
    by_cases eq : b = a
    · subst b
      exact Or.inl (by simp [exchange])
    · exact Or.inl (by simp [exchange,eq])

def Valid (edge : V → V → Prop) (allowed : V → C → Prop)
    (live : V → Prop) (f : V → C) : Prop :=
  (∀ x, live x → allowed x (f x)) ∧
    ∀ x y, live x → live y → edge x y → f x ≠ f y

def switched (f : V → C) (region : V → Prop) [DecidablePred region]
    (a b : C) (x : V) := if region x then exchange a b (f x) else f x

/-- Crossing a component boundary cannot create a new equality. -/
private theorem boundary_ne {a b x y : C} (old : x ≠ y)
    (separate : ¬ (UsesPair a b x ∧ UsesPair a b y)) : exchange a b x ≠ y := by
  by_cases inside : UsesPair a b x
  · intro collision
    exact separate ⟨inside,collision ▸ stays_inside inside⟩
  · rw [outside_fixed inside]
    exact old

/-- An arbitrary union of components of the two-color induced graph may be
interchanged if every changed vertex admits its new color. The region can
contain other colors because the interchange fixes them. -/
theorem preserves {edge : V → V → Prop} {allowed : V → C → Prop}
    {live : V → Prop} {f : V → C} (a b : C) (region : V → Prop) [DecidablePred region]
    (good : Valid edge allowed live f)
    (palette : ∀ x, live x → region x → allowed x (exchange a b (f x)))
    (closed : ∀ x y, live x → live y → edge x y → UsesPair a b (f x) →
      UsesPair a b (f y) → (region x ↔ region y)) :
    Valid edge allowed live (switched f region a b) := by
  constructor
  · intro x hx
    by_cases inX : region x
    · simpa only [switched,if_pos inX] using palette x hx inX
    · simpa only [switched,if_neg inX] using good.1 x hx
  · intro x y hx hy adjacent
    have old := good.2 x y hx hy adjacent
    by_cases inX : region x <;> by_cases inY : region y
    · simp only [switched,if_pos inX,if_pos inY]
      exact fun eq => old (exchange_injective a b eq)
    · simp only [switched,if_pos inX,if_neg inY]
      apply boundary_ne old
      exact fun both => inY ((closed x y hx hy adjacent both.1 both.2).mp inX)
    · simp only [switched,if_neg inX,if_pos inY]
      apply Ne.symm
      apply boundary_ne (Ne.symm old)
      exact fun both => inX ((closed x y hx hy adjacent both.2 both.1).mpr inY)
    · simpa only [switched,if_neg inX,if_neg inY] using old

/-- Add an uncolored vertex after all of its neighbors release its label. -/
theorem extend {edge : V → V → Prop} {allowed : V → C → Prop}
    {live : V → Prop} {f : V → C} [DecidableEq V] (v : V) (c : C)
    (good : Valid edge allowed live f) (fresh : ¬ live v) (permitted : allowed v c)
    (loopless : ¬ edge v v)
    (free : ∀ x, live x → edge v x ∨ edge x v → f x ≠ c) :
    Valid edge allowed (fun x => x = v ∨ live x) (fun x => if x = v then c else f x) := by
  constructor
  · intro x h
    rcases h with rfl | hx
    · simpa only [if_pos rfl] using permitted
    · have ne : x ≠ v := fun h => fresh (h ▸ hx)
      simpa only [if_neg ne] using good.1 x hx
  · intro x y lx ly hxy
    rcases lx with rfl | hx <;> rcases ly with rfl | hy
    · exact (loopless hxy).elim
    · have ne : y ≠ v := fun h => fresh (h ▸ hy)
      simpa only [if_pos rfl,if_neg ne] using Ne.symm (free y hy (Or.inl hxy))
    · have ne : x ≠ v := fun h => fresh (h ▸ hx)
      simpa only [if_pos rfl,if_neg ne] using free x hx (Or.inr hxy)
    · have nx : x ≠ v := fun h => fresh (h ▸ hx)
      have ny : y ≠ v := fun h => fresh (h ▸ hy)
      simpa only [if_neg nx,if_neg ny] using good.2 x y hx hy hxy

end E19KempeInterchange
#print axioms E19KempeInterchange.preserves
#print axioms E19KempeInterchange.extend
