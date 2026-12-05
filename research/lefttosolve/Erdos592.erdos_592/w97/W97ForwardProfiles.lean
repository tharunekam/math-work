/- SPDX-License-Identifier: Apache-2.0 -/
import Init

/-! One-sided row profiles in a triangle-free ordered graph.
Rows may have unboundedly many profiles as the row number varies. Only colors
from a vertex toward later rows contribute to its profile. -/
namespace W97ForwardProfiles
universe u

private theorem strict_of_steps (f : Nat → Nat) (h : ∀ i, f i < f (i+1)) :
    ∀ {i j}, i < j → f i < f j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with e | hlt
    · subst e; exact h _
    · exact Nat.lt_trans (ih hlt) (h j)

/-- Only the increasing orientation of edges is used. -/
theorem independent_subsequence (E : Nat → Nat → Prop)
    (tri : ∀ i j k, i < j → j < k → E i j → E i k → E j k → False) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧ ∀ i j, i < j → ¬ E (f i) (f j) := by
  classical
  by_cases dense : ∃ p, ∀ N : Nat, ∃ j, N ≤ j ∧ E p j
  · obtain ⟨p,hp⟩ := dense
    let pick (N : Nat) := Classical.choose (hp N)
    have chosen (N : Nat) : N ≤ pick N ∧ E p (pick N) := Classical.choose_spec (hp N)
    let f : Nat → Nat := Nat.rec (pick (p+1)) (fun _ prev => pick (prev+1))
    have step (i : Nat) : f i < f (i+1) := (chosen (f i+1)).1
    have inc : ∀ {i j}, i < j → f i < f j := fun h => strict_of_steps f step h
    have above (i : Nat) : p < f i := by
      induction i with
      | zero => exact (chosen (p+1)).1
      | succ i ih => exact Nat.lt_trans ih (step i)
    have edge (i : Nat) : E p (f i) := by
      cases i with
      | zero => exact (chosen (p+1)).2
      | succ i => exact (chosen (f i+1)).2
    exact ⟨f, fun _ _ h => inc h, fun i j h => tri p (f i) (f j)
      (above i) (inc h) (edge i) (edge j)⟩
  · have bounds (p : Nat) : ∃ N, ∀ j, N ≤ j → ¬ E p j := by
      apply Classical.byContradiction
      intro hn
      apply dense
      refine ⟨p,fun N => ?_⟩
      apply Classical.byContradiction
      intro hbad
      exact hn ⟨N,fun j hj edge => hbad ⟨j,hj,edge⟩⟩
    let cap (p : Nat) := Classical.choose (bounds p)
    have stop (p j : Nat) : cap p ≤ j → ¬ E p j := Classical.choose_spec (bounds p) j
    let f : Nat → Nat := Nat.rec 0 (fun _ prev => max (prev+1) (cap prev))
    have step (i : Nat) : f i < f (i+1) := Nat.le_max_left _ _
    have inc : ∀ {i j}, i < j → f i < f j := fun h => strict_of_steps f step h
    refine ⟨f, fun _ _ h => inc h, fun i j h => stop (f i) (f j) ?_⟩
    have hcap : cap (f i) ≤ f (i+1) := Nat.le_max_right _ _
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · exact he ▸ hcap
    · exact Nat.le_trans hcap (Nat.le_of_lt (inc hlt))

/-- A positive set survives one side of every binary partition. For an
additively indecomposable ordinal row, sets of the full row order type
satisfy this axiom by ordinal indivisibility. -/
structure RowMass (X : Type u) where
  large : (X → Prop) → Prop
  whole : large (fun _ => True)
  witness : ∀ S, large S → ∃ x, S x
  split : ∀ S, large S → ∀ p : X → Prop,
    large (fun x => S x ∧ p x) ∨ large (fun x => S x ∧ ¬ p x)

private theorem thin {X : Type u} (M : RowMass X) (P : X → Prop) (hP : M.large P)
    (n : Nat) (t : Nat → X → Prop) :
    ∃ S : X → Prop, M.large S ∧ (∀ x, S x → P x) ∧
      ∀ i, i < n → ∀ x y, S x → S y → (t i x ↔ t i y) := by
  induction n with
  | zero => exact ⟨P,hP,fun _ h => h,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨S,hS,sub,h⟩ := ih
    rcases M.split S hS (t n) with yes | no
    · refine ⟨_,yes,fun x hx => sub x hx.1,?_⟩
      intro i hi x y hx hy
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | he
      · subst e; exact ⟨fun _ => hy.2,fun _ => hx.2⟩
      · exact h i he x y hx.1 hy.1
    · refine ⟨_,no,fun x hx => sub x hx.1,?_⟩
      intro i hi x y hx hy
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e | he
      · subst e; exact ⟨fun a => (hx.2 a).elim,fun a => (hy.2 a).elim⟩
      · exact h i he x y hx.1 hy.1

/-- For independent rows, this yields an independent union of full row
pieces along a strictly increasing, hence cofinal, sequence of row numbers.
The row can be thinned before applying the theorem. The relation is allowed
to depend arbitrarily on the later vertex. -/
theorem full_rows_of_finite_forward_profiles
    (X : Nat → Type u) (M : ∀ n, RowMass (X n))
    (E : ∀ i j, X i → X j → Prop)
    (tri : ∀ i j k, i < j → j < k → ∀ x y z, E i j x y → E i k x z → E j k y z → False)
    (m : Nat → Nat) (c : ∀ i, X i → Fin (m i))
    (same : ∀ i j, i < j → ∀ x x' : X i, c i x = c i x' →
      ∀ y, E i j x y ↔ E i j x' y) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
      ∃ S : ∀ n, X (f n) → Prop, (∀ n, (M (f n)).large (S n)) ∧
        ∀ i j, i < j → ∀ x y, S i x → S j y → ¬ E (f i) (f j) x y := by
  classical
  let first (i : Nat) := thin (M i) _ (M i).whole (m i)
    (fun k x => (c i x).val = k)
  let A (i : Nat) := Classical.choose (first i)
  have ha (i : Nat) := Classical.choose_spec (first i)
  let a (i : Nat) := Classical.choose ((M i).witness (A i) (ha i).1)
  have ina (i : Nat) : A i (a i) := Classical.choose_spec ((M i).witness (A i) (ha i).1)
  have sameA (i : Nat) (x : X i) (hx : A i x) : c i x = c i (a i) := by
    apply Fin.ext
    exact ((ha i).2.2 _ (c i (a i)).isLt x (a i) hx (ina i)).mpr rfl
  let second (j : Nat) := thin (M j) (A j) (ha j).1 j (fun i y => E i j (a i) y)
  let B (j : Nat) := Classical.choose (second j)
  have hb (j : Nat) := Classical.choose_spec (second j)
  let b (j : Nat) := Classical.choose ((M j).witness (B j) (hb j).1)
  have inb (j : Nat) : B j (b j) := Classical.choose_spec ((M j).witness (B j) (hb j).1)
  have uniform (i j : Nat) (hij : i < j) (x : X i) (y : X j) (hx : B i x) (hy : B j y) :
      E i j x y ↔ E i j (b i) (b j) :=
    (same i j hij x _ (sameA i x ((hb i).2.1 x hx)) y).trans
    (((hb j).2.2 i hij y _ hy (inb j)).trans
      (same i j hij _ _ (sameA i (b i) ((hb i).2.1 _ (inb i))) (b j)).symm)
  obtain ⟨f,inc,ind⟩ := independent_subsequence (fun i j => E i j (b i) (b j))
    (fun i j k hij hjk => tri i j k hij hjk (b i) (b j) (b k))
  exact ⟨f,inc,fun n => B (f n),fun n => (hb (f n)).1,
    fun i j hij x y hx hy edge => ind i j hij ((uniform _ _ (inc i j hij) x y hx hy).mp edge)⟩

end W97ForwardProfiles
