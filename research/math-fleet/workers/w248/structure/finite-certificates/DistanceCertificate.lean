import Init

namespace MO515077.DistanceCertificate

/-- Paths in a directed graph, indexed by their exact length from the origin. -/
inductive Path {V : Type u} (origin : V) (edge : V → V → Prop) : V → Nat → Prop where
  | nil : Path origin edge origin 0
  | step {x y : V} {d : Nat} : Path origin edge x d → edge x y → Path origin edge y (d+1)

/-- A finite checker needs only these local tests to certify every distance
of a table. Finiteness and decidability are unnecessary for soundness. -/
structure Certificate {V : Type u} (origin : V) (edge : V → V → Prop) (label : V → Nat) : Prop where
  start : label origin = 0
  zero : ∀ x, label x = 0 → x = origin
  bound : ∀ x y, edge x y → label y ≤ label x + 1
  previous : ∀ y d, label y = d+1 → ∃ x, label x = d ∧ edge x y

variable {V : Type u} {origin : V} {edge : V → V → Prop} {label : V → Nat}

theorem lower (cert : Certificate origin edge label) {x : V} {d : Nat}
    (p : Path origin edge x d) : label x ≤ d := by
  induction p with
  | nil => simp [cert.start]
  | @step x y d _ h ih =>
    have := cert.bound x y h
    omega

theorem realize (cert : Certificate origin edge label) (d : Nat) :
    ∀ y, label y = d → Path origin edge y d := by
  induction d with
  | zero =>
    intro y h
    have he := cert.zero y h
    subst y
    exact .nil
  | succ d ih =>
    intro y h
    obtain ⟨x, hx, hxy⟩ := cert.previous y d h
    exact .step (ih x hx) hxy

theorem exact_distance (cert : Certificate origin edge label) (x : V) (d : Nat) :
    (Path origin edge x d ∧ ∀ e < d, ¬ Path origin edge x e) ↔ label x = d := by
  constructor
  · intro ⟨p, h⟩
    have l := lower cert p
    have q := realize cert (label x) x rfl
    have hn : ¬ label x < d := fun lt => h _ lt q
    omega
  · intro hd
    refine ⟨realize cert d x hd, ?_⟩
    intro e he p
    have := lower cert p
    omega

#print axioms lower
#print axioms realize
#print axioms exact_distance

end MO515077.DistanceCertificate
