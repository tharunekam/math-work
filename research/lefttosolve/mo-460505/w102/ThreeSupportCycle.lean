import Init

/-! A 27-point vector plane in the translation-invariant construction has three
long line orbits. Their projective supports meet pairwise in at most one point.
Every support must be crossed by another long orbit: otherwise its underlying
nine vector points would form a proper closed Steiner subsystem. We isolate
the finite incidence argument converting these assumptions to a directed
cycle of the three projective holes. -/

namespace ThreeSupportCycle

inductive Index where
  | first | second | third
  deriving DecidableEq

open Index

/-- An asymmetric relation on three vertices with an edge entering each vertex
contains one of the two directed three-cycles. -/
theorem cycle_of_incoming (R : Index → Index → Prop)
    (asym : ∀ {i j}, R i j → R j i → False)
    (incoming : ∀ j, ∃ i, R i j) :
    (R first second ∧ R second third ∧ R third first) ∨
    (R second first ∧ R third second ∧ R first third) := by
  have one : R second first ∨ R third first := by
    obtain ⟨i, e⟩ := incoming first
    cases i with
    | first => exact False.elim (asym e e)
    | second => exact Or.inl e
    | third => exact Or.inr e
  have two : R first second ∨ R third second := by
    obtain ⟨i, e⟩ := incoming second
    cases i with
    | first => exact Or.inl e
    | second => exact False.elim (asym e e)
    | third => exact Or.inr e
  have three : R first third ∨ R second third := by
    obtain ⟨i, e⟩ := incoming third
    cases i with
    | first => exact Or.inl e
    | second => exact Or.inr e
    | third => exact False.elim (asym e e)
  cases one with
  | inl ba =>
    have cb : R third second := two.elim (fun ab => False.elim (asym ba ab)) id
    have ac : R first third := three.elim id (fun bc => False.elim (asym cb bc))
    exact Or.inr ⟨ba, cb, ac⟩
  | inr ca =>
    have bc : R second third := three.elim (fun ac => False.elim (asym ca ac)) id
    have ab : R first second := two.elim id (fun cb => False.elim (asym bc cb))
    exact Or.inl ⟨ab, bc, ca⟩

universe u
variable {Point : Type u}

/-- A projective support is the union of its three orbit arms and its hole. -/
def OnSupport (arm : Index → Point → Prop) (hole : Index → Point)
    (i : Index) (p : Point) : Prop := arm i p ∨ p = hole i

/-- Support i crosses support j when an arm of i lies on the distinct support j. -/
def Crosses (arm : Index → Point → Prop) (hole : Index → Point)
    (i j : Index) : Prop :=
  i ≠ j ∧ ∃ p, arm i p ∧ OnSupport arm hole j p

/-- Pairwise disjoint arms, unique intersections of distinct supports, and a
crossing into every support force the holes to lie cyclically on the arms. -/
theorem holes_form_cycle (arm : Index → Point → Prop) (hole : Index → Point)
    (disjoint : ∀ {i j p}, i ≠ j → arm i p → arm j p → False)
    (thin : ∀ {i j p q}, i ≠ j →
      OnSupport arm hole i p → OnSupport arm hole j p →
      OnSupport arm hole i q → OnSupport arm hole j q → p = q)
    (incoming : ∀ j, ∃ i, Crosses arm hole i j) :
    (arm first (hole second) ∧ arm second (hole third) ∧ arm third (hole first)) ∨
    (arm second (hole first) ∧ arm third (hole second) ∧ arm first (hole third)) := by
  have asym : ∀ {i j}, Crosses arm hole i j → Crosses arm hole j i → False := by
    intro i j a b
    obtain ⟨different, p, hip, hjp⟩ := a
    obtain ⟨_, q, hjq, hiq⟩ := b
    have e : p = q := thin different (Or.inl hip) hjp hiq (Or.inl hjq)
    exact disjoint different (e ▸ hip) hjq
  have atHole : ∀ {i j}, Crosses arm hole i j → arm i (hole j) := by
    intro i j a
    obtain ⟨different, p, hip, hjp⟩ := a
    cases hjp with
    | inl hj => exact False.elim (disjoint different hip hj)
    | inr e => exact e ▸ hip
  cases cycle_of_incoming (Crosses arm hole) asym incoming with
  | inl e => exact Or.inl ⟨atHole e.1, atHole e.2.1, atHole e.2.2⟩
  | inr e => exact Or.inr ⟨atHole e.1, atHole e.2.1, atHole e.2.2⟩

end ThreeSupportCycle

#print axioms ThreeSupportCycle.cycle_of_incoming
#print axioms ThreeSupportCycle.holes_form_cycle
