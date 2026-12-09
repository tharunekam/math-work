module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.MinMax
public import Init.Data.Nat.Div.Lemmas
public import Init.RCases
public import Init.ByCases
public import Init.Omega

@[expose] public section

namespace InfiniteCoprimeSelection

/-- Iterating a supply of new values coprime to every positive modulus gives one
strictly increasing sequence, coprime in pairs and to an arbitrary fixed modulus. -/
theorem select (P : Nat → Nat → Prop)
    (supply : ∀ i m b : Nat, 0<m → ∃ d : Nat, b<d ∧ d.Coprime m ∧ P i d)
    (M : Nat) (hM : 0<M) (cut : Nat → Nat) :
    ∃ D : Nat → Nat,
      (∀ i, cut i<D i ∧ D i<D (i+1) ∧ (D i).Coprime M ∧ P i (D i)) ∧
      ∀ i j, i<j → (D i).Coprime (D j) := by
  let Pos := {m : Nat // 0<m}
  let pick (i : Nat) (m : Pos) := Classical.choose (supply i m.val (max (cut i) m.val) m.property)
  have good (i : Nat) (m : Pos) :
      max (cut i) m.val < pick i m ∧ (pick i m).Coprime m.val ∧ P i (pick i m) :=
    Classical.choose_spec (supply i m.val (max (cut i) m.val) m.property)
  let step (i : Nat) (m : Pos) : Pos :=
    ⟨m.val*pick i m, Nat.mul_pos m.property
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (good i m).1)⟩
  let C : Nat → Pos := Nat.rec ⟨M,hM⟩ step
  let D : Nat → Nat := fun i => pick i (C i)
  have advance (i : Nat) : (C (i+1)).val = (C i).val*D i := rfl
  have previous (i : Nat) : ∀ j, i<j → D i ∣ (C j).val := by
    intro j
    induction j with
    | zero => intro h; exact False.elim (Nat.not_lt_zero i h)
    | succ j ih =>
      intro h
      rw [advance]
      by_cases eq : i=j
      · subst j
        exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)
  have keep : ∀ j, M ∣ (C j).val := by
    intro j
    induction j with
    | zero => exact Nat.dvd_refl M
    | succ j ih => rw [advance]; exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)
  refine ⟨D,?_,?_⟩
  · intro i
    have here := good i (C i)
    have next := good (i+1) (C (i+1))
    have prev := Nat.le_of_dvd (C (i+1)).property (previous i (i+1) (Nat.lt_succ_self _))
    exact ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) here.1,
      Nat.lt_of_le_of_lt prev (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) next.1),
      Nat.Coprime.coprime_dvd_right (keep i) here.2.1,here.2.2⟩
  · intro i j lt
    exact Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right (previous i j lt) (good j (C j)).2.1)

end InfiniteCoprimeSelection
