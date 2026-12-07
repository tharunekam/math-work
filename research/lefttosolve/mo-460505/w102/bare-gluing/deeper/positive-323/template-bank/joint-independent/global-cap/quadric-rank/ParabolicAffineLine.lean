import Std

namespace ParabolicAffineLine

/-- A label describes a tangent cap point (h,0,r) and the additional
elliptic tangent equation x + b·y + c z = 0 inside its polar.
Five-vectors use digits in F3, with the least significant coordinate first. -/
structure Tangent where
  r : Nat
  h : Nat
  b : Nat
  c : Nat

def digit (x i : Nat) : Nat := x / 3^i % 3

def dot (u v : Nat) : Nat :=
  ([0,1,2,3,4] : List Nat).foldl
    (fun s i => (s + digit u i * digit v i) % 3) 0

def add (u v : Nat) : Nat :=
  ([0,1,2,3,4] : List Nat).foldl
    (fun s i => s + 3^i * ((digit u i + digit v i) % 3)) 0

def shiftBack (u v : Nat) : Nat :=
  ([0,1,2,3,4] : List Nat).foldl
    (fun s i => s + 3^i * ((digit u i + 3 - digit v i) % 3)) 0

def tangentValue (f : Tangent) (y : Nat) : Nat :=
  (3 - dot y y + dot f.b y + f.c) % 3

/-- The two geometric consequences supplied by an elliptic tangent
hyperplane at an occupied point of the tangent star. -/
structure Realizes (selected : Nat → Prop) (f : Tangent) : Prop where
  absent : ∀ y, dot f.r y = f.h → tangentValue f y = 0 → ¬ selected y
  required : ∀ y, dot f.r y = f.h → tangentValue f y ≠ 0 →
    selected y ∨ selected (add y f.r) ∨ selected (shiftBack y f.r)

theorem threePointContradiction (selected : Nat → Prop) (g f₀ f₁ f₂ : Tangent)
    (y : Nat) (hg : Realizes selected g)
    (h₀ : Realizes selected f₀) (h₁ : Realizes selected f₁)
    (h₂ : Realizes selected f₂)
    (required : dot g.r y = g.h ∧ tangentValue g y ≠ 0)
    (first : dot f₀.r y = f₀.h ∧ tangentValue f₀ y = 0)
    (second : dot f₁.r (add y g.r) = f₁.h ∧ tangentValue f₁ (add y g.r) = 0)
    (third : dot f₂.r (shiftBack y g.r) = f₂.h ∧ tangentValue f₂ (shiftBack y g.r) = 0) :
    False := by
  rcases hg.required y required.1 required.2 with h | h | h
  · exact h₀.absent y first.1 first.2 h
  · exact h₁.absent _ second.1 second.2 h
  · exact h₂.absent _ third.1 third.2 h

/-- The compulsory affine triple 8, 9, 22 in the representative with slope code 72. -/
theorem noStar72 (selected : Nat → Prop)
    (hg : Realizes selected ⟨13, 1, 83, 0⟩)
    (h₀ : Realizes selected ⟨37, 2, 163, 0⟩)
    (h₁ : Realizes selected ⟨35, 0, 25, 2⟩)
    (h₂ : Realizes selected ⟨47, 0, 25, 2⟩) : False := by
  exact threePointContradiction selected _ _ _ _ 8 hg h₀ h₁ h₂
    (by decide) (by decide) (by decide) (by decide)

/-- The compulsory affine triple 109, 122, 132 in the representative with slope code 185. -/
theorem noStar185 (selected : Nat → Prop)
    (hg : Realizes selected ⟨13, 1, 168, 0⟩)
    (h₀ : Realizes selected ⟨31, 2, 21, 0⟩)
    (h₁ : Realizes selected ⟨37, 1, 83, 0⟩)
    (h₂ : Realizes selected ⟨100, 2, 1, 1⟩) : False := by
  exact threePointContradiction selected _ _ _ _ 109 hg h₀ h₁ h₂
    (by decide) (by decide) (by decide) (by decide)

/-- The compulsory affine triple 219, 232, 236 in the representative with slope code 441. -/
theorem noStar441 (selected : Nat → Prop)
    (hg : Realizes selected ⟨13, 1, 31, 2⟩)
    (h₀ : Realizes selected ⟨38, 2, 184, 1⟩)
    (h₁ : Realizes selected ⟨89, 2, 15, 0⟩)
    (h₂ : Realizes selected ⟨39, 1, 8, 0⟩) : False := by
  exact threePointContradiction selected _ _ _ _ 219 hg h₀ h₁ h₂
    (by decide) (by decide) (by decide) (by decide)

end ParabolicAffineLine
