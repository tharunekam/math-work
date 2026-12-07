import FormalConjectures.ErdosProblems.«595»

namespace W868.LocalHomeConflicts

open SimpleGraph

variable {V I : Type*}

/-- A home assignment is symmetric; the local labels need only separate
different homes that meet in an actual triangle, not every pair of homes. -/
def LocalSeparates (G : SimpleGraph V) (home : V → V → I)
    (tag : V → I → ℕ) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    tag x (home x y) = tag x (home x z) → home x y = home x z

/-- Internal home colourings are required to avoid triangles whose three
edges all belong to that home. -/
def HomeSafe (G : SimpleGraph V) (home : V → V → I)
    (d : V → V → ℕ) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    home x y = home x z → home x y = home y z →
    ¬ (d x y = d x z ∧ d x y = d y z)

variable [LinearOrder V]

def code (home : V → V → I) (tag : V → I → ℕ)
    (d : V → V → ℕ) (x y : V) : ℕ × ℕ × ℕ :=
  if x ≤ y then (tag x (home x y), tag y (home x y), d x y)
  else (tag y (home y x), tag x (home y x), d y x)

theorem code_symm (home : V → V → I) (tag : V → I → ℕ)
    (d : V → V → ℕ) (x y : V) :
    code home tag d x y = code home tag d y x := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp [code, h.le, not_le_of_gt h]
  · rfl
  · simp [code, h.le, not_le_of_gt h]

theorem ordered_safe (G : SimpleGraph V) (home : V → V → I)
    (tag : V → I → ℕ) (d : V → V → ℕ)
    (hsym : ∀ x y, home x y = home y x)
    (localSep : LocalSeparates G home tag) (internal : HomeSafe G home d)
    {x y z : V} (hxy : x ≤ y) (hyz : y ≤ z)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) :
    ¬ (code home tag d x y = code home tag d x z ∧
      code home tag d x y = code home tag d y z) := by
  rintro ⟨a,b⟩
  have hxz := hxy.trans hyz
  simp only [code, if_pos hxy, if_pos hxz, if_pos hyz] at a b
  have e : home x y = home x z :=
    localSep x y z xy xz yz (congrArg Prod.fst a)
  have c := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) (a.symm.trans b)
  have f : home z x = home z y := localSep z x y xz.symm yz.symm xy (by
    rw [hsym z x, hsym z y]
    exact c)
  have g : home x y = home y z := e.trans (by
    rw [← hsym z x, ← hsym z y]
    exact f)
  exact internal x y z xy xz yz e g
    ⟨congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) a,
     congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) b⟩

end W868.LocalHomeConflicts

#print axioms W868.LocalHomeConflicts.ordered_safe
