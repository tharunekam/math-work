module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.ByCases
public import Init.RCases
public import Init.Omega
public section

namespace Erdos132.ExceptionalNine

abbrev Site := Fin 9
abbrev Graph := Site → Site → Prop
abbrev Shape := Fin 108

@[expose] def AdjacentPair (a b x y : Site) : Prop :=
  a ≠ b ∧ ((a=x ∧ b=y) ∨ (a=y ∧ b=x))

@[expose] def inserted (g : Graph) (a b : Site) : Graph :=
  fun x y => g x y ∨ AdjacentPair a b x y

@[expose] def marked : List (Site × Site) → Graph
  | [] => fun _ _ => False
  | e::es => inserted (marked es) e.1 e.2

@[expose] def Chart (g h : Graph) : Prop :=
  ∃ f : Site → Site, (∀ {a b}, f a=f b → a=b) ∧ ∀ x y, g x y ↔ h (f x) (f y)

theorem Chart.trans {f g h : Graph} (fg : Chart f g) (gh : Chart g h) : Chart f h := by
  obtain ⟨p, p_inj, pp⟩ := fg
  obtain ⟨q, q_inj, qq⟩ := gh
  exact ⟨fun x => q (p x), fun e => p_inj (q_inj e), fun x y => (pp x y).trans (qq (p x) (p y))⟩

theorem lift_insert {g h : Graph} (p : Site → Site)
    (inj : ∀ {a b}, p a=p b → a=b) (agree : ∀ x y, g x y ↔ h (p x) (p y))
    (a b : Site) : Chart (inserted g a b) (inserted h (p a) (p b)) := by
  have reflect (u v : Site) : p u = p v ↔ u=v := ⟨fun e => inj e, congrArg p⟩
  refine ⟨p, inj, ?_⟩
  intro x y
  simp only [inserted, AdjacentPair, ne_eq, reflect, agree]

/-- Certified one-edge augmentations generate all labelled graphs with at most six
    edges. Repeated edges and loops may be present in the input list. -/
theorem coverage (depth : Shape → Nat) (graph : Shape → Graph)
    (start : Shape) (startDepth : depth start=0) (startEmpty : ∀ x y, ¬graph start x y)
    (step : ∀ i, depth i<6 → ∀ a b, ∃ j, depth j ≤ depth i+1 ∧
      Chart (inserted (graph i) a b) (graph j))
    (edges : List (Site × Site)) (small : edges.length≤6) :
    ∃ i, depth i≤edges.length ∧ Chart (marked edges) (graph i) := by
  induction edges with
  | nil =>
    refine ⟨start, by simp [startDepth], id, fun e => e, ?_⟩
    intro x y
    exact ⟨False.elim, fun h => startEmpty x y h⟩
  | cons e tail ih =>
    have bound : tail.length<6 := by
      simp only [List.length_cons] at small
      omega
    obtain ⟨old, oldBound, f, inj, agree⟩ := ih (by omega)
    obtain ⟨new, newBound, chart⟩ := step old (by omega) (f e.1) (f e.2)
    refine ⟨new, ?_, (lift_insert f inj agree e.1 e.2).trans chart⟩
    simp only [List.length_cons]
    omega

end Erdos132.ExceptionalNine
#print axioms Erdos132.ExceptionalNine.coverage
