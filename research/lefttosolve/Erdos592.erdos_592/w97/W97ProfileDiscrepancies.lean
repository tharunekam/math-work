/- SPDX-License-Identifier: Apache-2.0 -/
import W97ForwardProfiles

namespace W97ProfileDiscrepancies

open W97ForwardProfiles
universe u

def FinitePred {X : Type u} (P : X → Prop) : Prop :=
  ∃ L : List X, ∀ x, P x → x ∈ L

/-- Every large piece contains a vertex outside any prescribed finite list. -/
def InfinitePieces {X : Type u} (M : RowMass X) : Prop :=
  ∀ S, M.large S → ∀ L : List X, ∃ x, S x ∧ x ∉ L

abbrev Relation (X : Nat → Type u) := ∀ i j, X i → X j → Prop

/-- The quotient records the template color of each homogeneous rectangle. -/
structure Quotient (X : Nat → Type u) (M : ∀ i, RowMass (X i)) (T : Relation X) where
  piece : ∀ i, X i → Prop
  large : ∀ i, (M i).large (piece i)
  edge : Nat → Nat → Prop
  homogeneous : ∀ i j, i < j → ∀ x y, piece i x → piece j y → (T i j x y ↔ edge i j)

private theorem homogeneous_tests {X : Type u} (M : RowMass X) (tests : List (X → Prop)) :
    ∃ S, M.large S ∧ ∀ t ∈ tests, ∀ x y, S x → S y → (t x ↔ t y) := by
  induction tests with
  | nil => exact ⟨_, M.whole, by simp⟩
  | cons t tests ih =>
    obtain ⟨A, hA, uniform⟩ := ih
    have select : ∃ B, M.large B ∧ (∀ x, B x → A x) ∧ ∀ x y, B x → B y → (t x ↔ t y) := by
      rcases M.split A hA t with h | h
      · exact ⟨_, h, fun _ hx => hx.1, fun _ _ hx hy => ⟨fun _ => hy.2, fun _ => hx.2⟩⟩
      · exact ⟨_, h, fun _ hx => hx.1,
          fun _ _ hx hy => ⟨fun e => (hx.2 e).elim, fun e => (hy.2 e).elim⟩⟩
    obtain ⟨B, hB, sub, fixed⟩ := select
    refine ⟨B, hB, ?_⟩
    intro s hs x y hx hy
    rcases List.mem_cons.mp hs with h | h
    · subst s; exact fixed x y hx hy
    · exact uniform _ h x y (sub _ hx) (sub _ hy)

/-- Simultaneously fix the current row's profile and its colors from a
representative of each profile in each earlier row. The finite collection
of tests depends on the row; no uniform bound on profile counts is needed. -/
theorem homogeneous_quotient
    (X : Nat → Type u) (M : ∀ i, RowMass (X i)) (T : Relation X)
    (m : Nat → Nat) (c : ∀ i, X i → Fin (m i))
    (same : ∀ i j, i < j → ∀ x x' : X i, c i x = c i x' →
      ∀ y, T i j x y ↔ T i j x' y) : Nonempty (Quotient X M T) := by
  classical
  let rep (i : Nat) (t : Fin (m i)) : X i :=
    if h : ∃ x, c i x = t then Classical.choose h
    else Classical.choose ((M i).witness _ (M i).whole)
  have rep_color (i : Nat) (x : X i) : c i (rep i (c i x)) = c i x := by
    have h : ∃ y, c i y = c i x := ⟨x, rfl⟩
    simp only [rep, dif_pos h]
    exact Classical.choose_spec h
  let own (j : Nat) : List (X j → Prop) :=
    List.ofFn (fun k : Fin (m j) => fun x => c j x = k)
  let past (j : Nat) : List (X j → Prop) := (List.finRange j).flatMap fun i =>
    List.ofFn (fun k : Fin (m i.val) => fun y => T i.val j (rep i.val k) y)
  let pick (j : Nat) := homogeneous_tests (M j) (own j ++ past j)
  let B (j : Nat) := Classical.choose (pick j)
  have props (j : Nat) := Classical.choose_spec (pick j)
  let a (j : Nat) := Classical.choose ((M j).witness (B j) (props j).1)
  have mem (j : Nat) : B j (a j) := Classical.choose_spec ((M j).witness (B j) (props j).1)
  refine ⟨⟨B, fun j => (props j).1, fun i j => T i j (a i) (a j), ?_⟩⟩
  intro i j hij x y hx hy
  have ownMem : (fun z => c i z = c i (a i)) ∈ own i :=
    List.mem_ofFn.mpr ⟨c i (a i), rfl⟩
  have hxcolor : c i x = c i (a i) :=
    ((props i).2 _ (List.mem_append_left _ ownMem) x (a i) hx (mem i)).mpr rfl
  let r := rep i (c i (a i))
  have hr : c i r = c i (a i) := rep_color _ _
  have pastMem : (fun z => T i j r z) ∈ past j := by
    apply List.mem_flatMap.mpr
    exact ⟨⟨i, hij⟩, List.mem_finRange _, List.mem_ofFn.mpr ⟨c i (a i), rfl⟩⟩
  exact (same i j hij x r (hxcolor.trans hr.symm) y).trans
    (((props j).2 _ (List.mem_append_right _ pastMem) y (a j) hy (mem j)).trans
      (same i j hij r (a i) hr (a j)))

/-- A blue triangle in the quotient would lift to an actual triangle.
Pick its middle vertex outside one finite exceptional set, then its last
vertex outside the union of the two earlier vertices' exceptional sets. -/
theorem quotient_triangle_free
    {X : Nat → Type u} {M : ∀ i, RowMass (X i)} {T : Relation X}
    (Q : Quotient X M T) (G : Relation X)
    (tri : ∀ i j k, i < j → j < k → ∀ x y z,
      G i j x y → G i k x z → G j k y z → False)
    (avoid : ∀ i, InfinitePieces (M i))
    (missing : ∀ i j, i < j → ∀ x, FinitePred (fun y => T i j x y ∧ ¬ G i j x y)) :
    ∀ i j k, i < j → j < k → Q.edge i j → Q.edge i k → Q.edge j k → False := by
  classical
  intro i j k hij hjk eij eik ejk
  have hik := Nat.lt_trans hij hjk
  obtain ⟨x, hx⟩ := (M i).witness _ (Q.large i)
  obtain ⟨L, cover⟩ := missing i j hij x
  obtain ⟨y, hy, out⟩ := avoid j _ (Q.large j) L
  have gxy : G i j x y := Classical.byContradiction (fun nog =>
    out (cover y ⟨(Q.homogeneous i j hij x y hx hy).mpr eij, nog⟩))
  obtain ⟨A, ca⟩ := missing i k hik x
  obtain ⟨B, cb⟩ := missing j k hjk y
  obtain ⟨z, hz, outside⟩ := avoid k _ (Q.large k) (A ++ B)
  exact tri i j k hij hjk x y z gxy
    (Classical.byContradiction (fun nog => outside (List.mem_append_left B
      (ca z ⟨(Q.homogeneous i k hik x z hx hz).mpr eik, nog⟩))))
    (Classical.byContradiction (fun nog => outside (List.mem_append_right A
      (cb z ⟨(Q.homogeneous j k hjk y z hy hz).mpr ejk, nog⟩))))

structure RedPieces (X : Nat → Type u) (M : ∀ i, RowMass (X i)) (T : Relation X) where
  rows : Nat → Nat
  increasing : ∀ i j, i < j → rows i < rows j
  piece : ∀ n, X (rows n) → Prop
  large : ∀ i, (M (rows i)).large (piece i)
  red : ∀ i j, i < j → ∀ x y, piece i x → piece j y → ¬ T (rows i) (rows j) x y

theorem RedPieces.cofinal {X : Nat → Type u} {M T} (S : RedPieces X M T) (N : Nat) :
    ∃ n, N ≤ S.rows n := by
  refine ⟨N, ?_⟩
  induction N with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (S.increasing n (n+1) (Nat.lt_succ_self _))

def ForwardFinite {X : Nat → Type u} {M T} (S : RedPieces X M T) (G : Relation X) : Prop :=
  ∀ i j, i < j → ∀ x, S.piece i x →
    FinitePred (fun y => S.piece j y ∧ G (S.rows i) (S.rows j) x y)

def BackwardFinite {X : Nat → Type u} {M T} (S : RedPieces X M T) (G : Relation X) : Prop :=
  ∀ i j, i < j → ∀ y, S.piece j y →
    FinitePred (fun x => S.piece i x ∧ G (S.rows i) (S.rows j) x y)

/-- Finite discrepancies seen from earlier vertices suffice to select the
red template rectangles and bound each forward degree inside them. -/
theorem forward_finite_selection
    (X : Nat → Type u) (M : ∀ i, RowMass (X i)) (T G : Relation X)
    (tri : ∀ i j k, i < j → j < k → ∀ x y z,
      G i j x y → G i k x z → G j k y z → False)
    (avoid : ∀ i, InfinitePieces (M i))
    (m : Nat → Nat) (c : ∀ i, X i → Fin (m i))
    (same : ∀ i j, i < j → ∀ x x' : X i, c i x = c i x' →
      ∀ y, T i j x y ↔ T i j x' y)
    (forward : ∀ i j, i < j → ∀ x, FinitePred (fun y => ¬ (T i j x y ↔ G i j x y))) :
    ∃ S : RedPieces X M T, ForwardFinite S G := by
  obtain ⟨Q⟩ := homogeneous_quotient X M T m c same
  have misses i j (hij : i < j) (x : X i) : FinitePred (fun y => T i j x y ∧ ¬ G i j x y) := by
    obtain ⟨L, hL⟩ := forward i j hij x
    exact ⟨L, fun y hy => hL y (fun e => hy.2 (e.mp hy.1))⟩
  obtain ⟨f, increasing, independent⟩ := independent_subsequence Q.edge
    (quotient_triangle_free Q G tri avoid misses)
  let S : RedPieces X M T :=
    ⟨f, increasing, fun n => Q.piece (f n), fun n => Q.large (f n),
      fun i j h x y hx hy t => independent i j h
        ((Q.homogeneous _ _ (increasing i j h) x y hx hy).mp t)⟩
  refine ⟨S, ?_⟩
  intro i j hij x hx
  obtain ⟨L, cover⟩ := forward _ _ (S.increasing i j hij) x
  exact ⟨L, fun y hy => cover y (fun e => S.red i j hij x y hx hy.1 (e.mpr hy.2))⟩

/-- The reverse direction only needs finiteness of extra actual blue edges;
these are all the actual edges on a selected template-red rectangle. -/
theorem backward_finite_of_red
    {X : Nat → Type u} {M T} (S : RedPieces X M T) (G : Relation X)
    (extra : ∀ i j, i < j → ∀ y, FinitePred (fun x => G i j x y ∧ ¬ T i j x y)) :
    BackwardFinite S G := by
  intro i j hij y hy
  obtain ⟨L, cover⟩ := extra _ _ (S.increasing i j hij) y
  exact ⟨L, fun x hx => cover x ⟨hx.2, S.red i j hij x y hx.1 hy⟩⟩

/-- Two-sided finite actual degree on all selected pairs. Reverse errors
need only cover template-red, actual-blue edges. -/
theorem locally_finite_selection
    (X : Nat → Type u) (M : ∀ i, RowMass (X i)) (T G : Relation X)
    (tri : ∀ i j k, i < j → j < k → ∀ x y z,
      G i j x y → G i k x z → G j k y z → False)
    (avoid : ∀ i, InfinitePieces (M i))
    (m : Nat → Nat) (c : ∀ i, X i → Fin (m i))
    (same : ∀ i j, i < j → ∀ x x' : X i, c i x = c i x' →
      ∀ y, T i j x y ↔ T i j x' y)
    (forward : ∀ i j, i < j → ∀ x, FinitePred (fun y => ¬ (T i j x y ↔ G i j x y)))
    (reverseExtra : ∀ i j, i < j → ∀ y, FinitePred (fun x => G i j x y ∧ ¬ T i j x y)) :
    ∃ S : RedPieces X M T, ForwardFinite S G ∧ BackwardFinite S G := by
  obtain ⟨S, h⟩ := forward_finite_selection X M T G tri avoid m c same forward
  exact ⟨S, h, backward_finite_of_red S G reverseExtra⟩

#print axioms locally_finite_selection
#print axioms homogeneous_quotient
#print axioms quotient_triangle_free
#print axioms forward_finite_selection
#print axioms backward_finite_of_red

end W97ProfileDiscrepancies
