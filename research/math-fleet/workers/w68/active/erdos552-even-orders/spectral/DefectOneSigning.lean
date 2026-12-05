import DefectOneOrbit

/-! Choose one representative in every two-point orbit. A quotient edge
gets weight one when its neighbor is the partner of the chosen endpoint.
A quotient square with even total weight would lift to a quadrilateral. -/

namespace W68DefectOneOrbit

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

instance orbitNonempty (T : V → V) [Nonempty V] : Nonempty (Orbit T) :=
  ⟨project T (Classical.arbitrary V)⟩

noncomputable def representative (T : V → V) (X : Orbit T) : V :=
  Classical.choose (project_surjective T X)

theorem project_representative (T : V → V) (X : Orbit T) :
    project T (representative T X) = X := Classical.choose_spec (project_surjective T X)

noncomputable def point (T : V → V) (X : Orbit T) : Bool → V
  | false => representative T X
  | true => T (representative T X)

theorem project_point (T : V → V) (invol : Function.Involutive T) (X : Orbit T) (b : Bool) :
    project T (point T X b) = X := by
  cases b with
  | false => exact project_representative T X
  | true => exact (project_partner T invol _).trans (project_representative T X)

theorem partner_point (T : V → V) (invol : Function.Involutive T) (X : Orbit T) (b : Bool) :
    T (point T X b) = point T X (!b) := by
  cases b with
  | false => rfl
  | true => exact invol _

noncomputable def orbitCoordinates (T : V → V) (invol : Function.Involutive T)
    (fixed_free : ∀ v, T v ≠ v) : Orbit T × Bool ≃ V := by
  apply Equiv.ofBijective (fun p : Orbit T × Bool => point T p.1 p.2)
  constructor
  · rintro ⟨X, s⟩ ⟨Y, t⟩ equal
    change point T X s = point T Y t at equal
    have xy : X = Y := (project_point T invol X s).symm.trans
      ((congrArg (project T) equal).trans (project_point T invol Y t))
    subst Y
    cases s <;> cases t
    · rfl
    · exact (fixed_free _ equal.symm).elim
    · exact (fixed_free _ equal).elim
    · rfl
  · intro v
    have eq := (project_representative T (project T v)).symm
    rcases (project_eq_iff T invol _ _).mp eq with h | h
    · exact ⟨(project T v, false), h.symm⟩
    · exact ⟨(project T v, true), h.symm⟩

theorem card_orbits (T : V → V) (invol : Function.Involutive T) (fixed_free : ∀ v, T v ≠ v) :
    Fintype.card (Orbit T) * 2 = Fintype.card V := by
  simpa only [Fintype.card_prod, Fintype.card_bool] using
    Fintype.card_congr (orbitCoordinates T invol fixed_free)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (T : G ≃g G)

noncomputable def crosses (X Y : Orbit T) : Bool :=
  if G.Adj (representative T X) (representative T Y) then false else true

noncomputable def weight (X Y : Orbit T) : ℤ :=
  if crosses G T X Y then 1 else 0

theorem weight_symm (X Y : Orbit T) : weight G T X Y = weight G T Y X := by
  unfold weight crosses
  rw [G.adj_comm (representative T X) (representative T Y)]

private def nextPhase (s edge : Bool) : Bool := if s then !edge else edge

private theorem representative_edge (invol : Function.Involutive T) {X Y : Orbit T}
    (edge : (graph G T).Adj X Y) :
    G.Adj (representative T X) (point T Y (crosses G T X Y)) := by
  by_cases direct : G.Adj (representative T X) (representative T Y)
  · simpa only [crosses, if_pos direct, point] using direct
  · have lifted : (graph G T).Adj (project T (representative T X)) Y := by
      simpa only [project_representative] using edge
    obtain ⟨y, hy, eq⟩ := lift_neighbor G T invol lifted
    have same := (project_eq_iff T invol y (representative T Y)).mp
      (eq.trans (project_representative T Y).symm)
    rcases same with h | h
    · exact (direct (h ▸ hy)).elim
    · simpa only [crosses, if_neg direct, point, h] using hy

private theorem lifted_edge (invol : Function.Involutive T) {X Y : Orbit T}
    (edge : (graph G T).Adj X Y) (s : Bool) :
    G.Adj (point T X s) (point T Y (nextPhase s (crosses G T X Y))) := by
  cases s with
  | false => exact representative_edge G T invol edge
  | true =>
    have h := T.map_adj_iff.mpr (representative_edge G T invol edge)
    change G.Adj (T (representative T X)) (point T Y (!(crosses G T X Y)))
    rw [← partner_point T invol Y (crosses G T X Y)]
    exact h

private theorem odd_of_return (a b c d : Bool) :
    nextPhase (nextPhase (nextPhase a b) c) d = true →
      Odd ((if a then (1 : ℤ) else 0) + (if b then 1 else 0) +
        (if c then 1 else 0) + (if d then 1 else 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The two diagonal inequalities and the four quotient edges describe a
simple square; each such square has odd total edge weight. -/
theorem square_weight_odd (free : ¬ (cycleGraph 4).IsContained G)
    (invol : Function.Involutive T) {X Y Z W : Orbit T} (xz : X ≠ Z) (yw : Y ≠ W)
    (xy : (graph G T).Adj X Y) (yz : (graph G T).Adj Y Z) (zw : (graph G T).Adj Z W)
    (wx : (graph G T).Adj W X) :
    Odd (weight G T X Y + weight G T Y Z + weight G T Z W + weight G T W X) := by
  let b := crosses G T X Y
  let c := nextPhase b (crosses G T Y Z)
  let d := nextPhase c (crosses G T Z W)
  let endPhase := nextPhase d (crosses G T W X)
  have hxy : G.Adj (point T X false) (point T Y b) := lifted_edge G T invol xy false
  have hyz : G.Adj (point T Y b) (point T Z c) := lifted_edge G T invol yz b
  have hzw : G.Adj (point T Z c) (point T W d) := lifted_edge G T invol zw c
  have hwx : G.Adj (point T W d) (point T X endPhase) := lifted_edge G T invol wx d
  have diag₁ : point T X false ≠ point T Z c := by
    intro e
    exact xz ((project_point T invol X false).symm.trans
      ((congrArg (project T) e).trans (project_point T invol Z c)))
  have diag₂ : point T Y b ≠ point T W d := by
    intro e
    exact yw ((project_point T invol Y b).symm.trans
      ((congrArg (project T) e).trans (project_point T invol W d)))
  have returned : endPhase = true := by
    cases last : endPhase with
    | false =>
      rw [last] at hwx
      exact (free (W18Counting.cycle_four_of_two_common G diag₁ diag₂ hxy hyz.symm hwx.symm hzw)).elim
    | true => rfl
  exact odd_of_return (crosses G T X Y) (crosses G T Y Z) (crosses G T Z W) (crosses G T W X) returned

theorem exists_square_signing (free : ¬ (cycleGraph 4).IsContained G)
    (invol : Function.Involutive T) :
    ∃ σ : Orbit T → Orbit T → ℤ, (∀ X Y, σ X Y = σ Y X) ∧
      ∀ X Y Z W, X ≠ Z → Y ≠ W → (graph G T).Adj X Y → (graph G T).Adj Y Z →
        (graph G T).Adj Z W → (graph G T).Adj W X → Odd (σ X Y + σ Y Z + σ Z W + σ W X) :=
  ⟨weight G T, weight_symm G T, fun _ _ _ _ xz yw xy yz zw wx =>
    square_weight_odd G T free invol xz yw xy yz zw wx⟩

#print axioms W68DefectOneOrbit.card_orbits
#print axioms W68DefectOneOrbit.exists_square_signing

end W68DefectOneOrbit
