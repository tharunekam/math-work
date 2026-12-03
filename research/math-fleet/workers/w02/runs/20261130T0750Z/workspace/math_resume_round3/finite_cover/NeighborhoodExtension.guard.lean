namespace MathFleetColorCoverAudit

universe u_ng v_ng w_ng

-- Fix the meanings of the three new definitions used in the theorem statements.
example {X : Type u_ng} {A : Type v_ng} (F : _root_.SimpleGraph X)
    (S : A → _root_.Set X) (q : _root_.Nat) :
    _root_.MathFleetColorCover.Covers F S q ↔
      ∀ paint : F.Coloring (_root_.Fin q), ∀ omitted : _root_.Fin q,
        ∃ a : A, ∀ d : _root_.Fin q, d ≠ omitted →
          ∃ x : X, x ∈ S a ∧ paint x = d := Iff.rfl

example {X : Type u_ng} (F : _root_.SimpleGraph X) (q m : _root_.Nat) :
    m ∈ _root_.MathFleetColorCover.coverSizes F q ↔
      ∃ S : _root_.Fin m → _root_.Set X,
        (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q := Iff.rfl

example {X : Type u_ng} (F : _root_.SimpleGraph X) (q : _root_.Nat) :
    _root_.MathFleetColorCover.tau F q =
      _root_.InfSet.sInf (_root_.MathFleetColorCover.coverSizes F q) := rfl

theorem full_neighborhood_cover
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q : _root_.Nat}
    (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∀ paint : F.Coloring (_root_.Fin q), ∀ omitted : _root_.Fin q,
      ∃ v : X, ∀ d : _root_.Fin q, d ≠ omitted →
        ∃ x : X, x ∈ F.neighborSet v ∧ paint x = d :=
  _root_.MathFleetColorCover.full_neighborhood_cover F hχ

theorem full_neighborhood_extension
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q : _root_.Nat}
    (hq : 0 < q) (hχ : F.chromaticNumber = (q : ℕ∞)) :
    (_root_.MathFleetColorCover.extension F (fun v : X => F.neighborSet v)).chromaticNumber =
      (q : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.full_neighborhood_extension F hq hχ

theorem covers_reindex
    {X : Type u_ng} {A : Type v_ng} {B : Type w_ng} (F : _root_.SimpleGraph X)
    (S : A → _root_.Set X) {q : _root_.Nat} (hS : _root_.MathFleetColorCover.Covers F S q)
    (p : B → A) (hp : _root_.Function.Surjective p) :
    _root_.MathFleetColorCover.Covers F (fun b : B => S (p b)) q :=
  _root_.MathFleetColorCover.covers_reindex F S hS p hp

theorem exists_finite_independent_cover
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∃ S : _root_.Fin (_root_.Fintype.card X) → _root_.Set X,
      (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q :=
  _root_.MathFleetColorCover.exists_finite_independent_cover F htri hχ

theorem coverSizes_nonempty
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    (_root_.MathFleetColorCover.coverSizes F q).Nonempty :=
  _root_.MathFleetColorCover.coverSizes_nonempty F htri hχ

theorem tau_attained
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∃ S : _root_.Fin (_root_.MathFleetColorCover.tau F q) → _root_.Set X,
      (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q :=
  _root_.MathFleetColorCover.tau_attained F htri hχ

theorem tau_le_of_cover
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q m : _root_.Nat}
    (S : _root_.Fin m → _root_.Set X) (hstab : ∀ j, F.IsIndepSet (S j))
    (hcovers : _root_.MathFleetColorCover.Covers F S q) :
    _root_.MathFleetColorCover.tau F q ≤ m :=
  _root_.MathFleetColorCover.tau_le_of_cover F S hstab hcovers

theorem tau_le_card
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    _root_.MathFleetColorCover.tau F q ≤ _root_.Fintype.card X :=
  _root_.MathFleetColorCover.tau_le_card F htri hχ

end MathFleetColorCoverAudit
