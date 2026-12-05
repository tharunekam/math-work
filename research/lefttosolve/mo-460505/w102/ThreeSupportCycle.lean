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
theorem cycle_of_incoming (R : Index â Index â Prop)
    (asym : â {i j}, R i j â R j i â False)
    (incoming : â j, â i, R i j) :
    (R first second â§ R second third â§ R third first) â¨
    (R second first â§ R third second â§ R first third) := by
  have one : R second first â¨ R third first := by
    obtain â¨i, eâ© := incoming first
    cases i with
    | first => exact False.elim (asym e e)
    | second => exact Or.inl e
    | third => exact Or.inr e
  have two : R first second â¨ R third second := by
    obtain â¨i, eâ© := incoming second
    cases i with
    | first => exact Or.inl e
    | second => exact False.elim (asym e e)
    | third => exact Or.inr e
  have three : R first third â¨ R second third := by
    obtain â¨i, eâ© := incoming third
    cases i with
    | first => exact Or.inl e
    | second => exact Or.inr e
    | third => exact False.elim (asym e e)
  cases one with
  | inl ba =>
    have cb : R third second := two.elim (fun ab => False.elim (asym ba ab)) id
    have ac : R first third := three.elim id (fun bc => False.elim (asym cb bc))
    exact Or.inr â¨ba, cb, acâ©
  | inr ca =>
    have bc : R second third := three.elim (fun ac => False.elim (asym ca ac)) id
    have ab : R first second := two.elim id (fun cb => False.elim (asym bc cb))
    exact Or.inl â¨ab, bc, caâ©

universe u
variable {Point : Type u}

/-- A projective support is the union of its three orbit arms and its hole. -/
def OnSupport (arm : Index â Point â Prop) (hole : Index â Point)
    (i : Index) (p : Point) : Prop := arm i p â¨ p = hole i

/-- Support i crosses support j when an arm of i lies on the distinct support j. -/
def Crosses (arm : Index â Point â Prop) (hole : Index â Point)
    (i j : Index) : Prop :=
  i â  j â§ â p, arm i p â§ OnSupport arm hole j p

/-- Pairwise disjoint arms, unique intersections of distinct supports, and a
crossing into every support force the holes to lie cyclically on the arms. -/
theorem holes_form_cycle (arm : Index â Point â Prop) (hole : Index â Point)
    (disjoint : â {i j p}, i â  j â arm i p â arm j p â False)
    (thin : â {i j p q}, i â  j â
      OnSupport arm hole i p â OnSupport arm hole j p â
      OnSupport arm hole i q â OnSupport arm hole j q â p = q)
    (incoming : â j, â i, Crosses arm hole i j) :
    (arm first (hole second) â§ arm second (hole third) â§ arm third (hole first)) â¨
    (arm second (hole first) â§ arm third (hole second) â§ arm first (hole third)) := by
  have asym : â {i j}, Crosses arm hole i j â Crosses arm hole j i â False := by
    intro i j a b
    obtain â¨different, p, hip, hjpâ© := a
    obtain â¨_, q, hjq, hiqâ© := b
    have e : p = q := thin different (Or.inl hip) hjp hiq (Or.inl hjq)
    exact disjoint different (e â¸ hip) hjq
  have atHole : â {i j}, Crosses arm hole i j â arm i (hole j) := by
    intro i j a
    obtain â¨different, p, hip, hjpâ© := a
    cases hjp with
    | inl hj => exact False.elim (disjoint different hip hj)
    | inr e => exact e â¸ hip
  cases cycle_of_incoming (Crosses arm hole) asym incoming with
  | inl e => exact Or.inl â¨atHole e.1, atHole e.2.1, atHole e.2.2â©
  | inr e => exact Or.inr â¨atHole e.1, atHole e.2.1, atHole e.2.2â©

end ThreeSupportCycle

#print axioms ThreeSupportCycle.cycle_of_incoming
#print axioms ThreeSupportCycle.holes_form_cycle
