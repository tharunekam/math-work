/- SPDX-License-Identifier: Apache-2.0 -/
import W19AdaptiveRows
import W19CubicRowRankGap

namespace W97AdaptiveCuts
open Ordinal Set Erdos591Proof W97CubicForwardProfiles W97CubicRowRankGap
noncomputable section

abbrev Source (A : ℕ → Set Host) := ↥(⋃ i, A i)

abbrev Good (G : SimpleGraph Host) (A : ℕ → Set Host) (b : ℕ → ℕ) (x : Source A) (j : ℕ) :=
  typeLT (neighborSection G (A j) x.val) < typeLT (Row (b j))

abbrev highCenters (G : SimpleGraph Host) (A : ℕ → Set Host) (b : ℕ → ℕ)
    (i j : ℕ) : Set Host :=
  {x | x ∈ A i ∧ typeLT (Row (b j)) ≤ typeLT (neighborSection G (A j) x)}

abbrev Cell (A : ℕ → Set Host) (b k : ℕ → ℕ)
    (d : ∀ j, Row (k j) ×ₗ Row (b j) → A j) (code : ∀ j, ℕ → Row (k j))
    (j c : ℕ) (x : Source A) : Prop :=
  ∃ t : Row (b j), x.val = (d j (toLex (code j c, t))).val

private theorem monotone_rank {n m : ℕ} (h : n ≤ m) : typeLT (Row n) ≤ typeLT (Row m) := by
  have hp : 0 < typeLT Alphabet := zero_lt_one.trans (one_lt_two.trans_le Fact.out)
  calc typeLT (Row n) = (typeLT Alphabet)^n := tupleType Alphabet n
       _ ≤ (typeLT Alphabet)^m := by
         simpa only [opow_natCast] using
           (opow_le_opow_right hp (show (n : Ordinal) ≤ (m : Ordinal) from Nat.cast_le.mpr h))
       _ = typeLT (Row m) := (tupleType Alphabet m).symm

/-- An opening row dominates all earlier ambient neighborhood ranks. Within
one requested cell a finite set of cuts excludes both former neighbors and
points with a large section in any currently open destination. -/
theorem rules (G : SimpleGraph Host) (A : ℕ → Set Host) (b k : ℕ → ℕ)
    (d : ∀ j, Row (k j) ×ₗ Row (b j) → A j) (hd : ∀ j, StrictMono (d j))
    (code : ∀ j, ℕ → Row (k j)) (growth : ∀ j, j ≤ b j)
    (ambient : ∀ x : Source A, ∃ m, typeLT (G.neighborSet x.val) < typeLT (Row m))
    (within : ∀ i, G.IsIndepSet (A i))
    (small : ∀ i j, i ≠ j → typeLT (highCenters G A b i j) < typeLT (Row (b i))) :
    W97AdaptiveRows.Rules (Source A) (Cell A b k d code) (fun x y => G.Adj x.val y.val)
      (Good G A b) := by
  classical
  have pos (n : ℕ) : 0 < typeLT (Row n) := by rw [row_type]; exact opow_pos _ omega0_pos
  have self (i : ℕ) (x : Host) (hx : x ∈ A i) : neighborSection G (A i) x = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hy => within i hx hy.1 hy.2.ne hy.2
  have allSmall (i j : ℕ) : typeLT (highCenters G A b i j) < typeLT (Row (b i)) := by
    by_cases h : i = j
    · subst j
      have empty : highCenters G A b i i = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have ge := hx.2
        have sub : neighborSection G (A i) x ⊆ (∅ : Set Host) :=
          le_of_eq (self i x hx.1)
        have zero : typeLT (neighborSection G (A i) x) ≤ 0 :=
          (type_mono sub).trans_eq (type_eq_zero_of_empty _)
        exact (not_le_of_gt (pos _)) (ge.trans zero)
      have sub : highCenters G A b i i ⊆ (∅ : Set Host) := le_of_eq empty
      exact (type_mono sub).trans_lt
        ((show typeLT (∅ : Set Host) = 0 from type_eq_zero_of_empty _).symm ▸ pos _)
    · exact small _ _ h
  choose bound bounded using ambient
  constructor
  · intro n rows past
    let m := Finset.univ.sup (fun i : Fin n => max (rows i) (bound (past i)))
    have cover (i : Fin n) : max (rows i) (bound (past i)) ≤ m :=
      Finset.le_sup (f := fun i : Fin n => max (rows i) (bound (past i))) (Finset.mem_univ i)
    refine ⟨m+1, fun i => Nat.lt_succ_of_le ((Nat.le_max_left _ _).trans (cover i)), ?_⟩
    intro i
    have h : bound (past i) ≤ b (m+1) :=
      (Nat.le_max_right _ _).trans ((cover i).trans ((Nat.le_succ m).trans (growth _)))
    have sub : neighborSection G (A (m+1)) (past i).val ⊆ G.neighborSet (past i).val :=
      fun _ hy => hy.2
    exact (type_mono sub).trans_lt ((bounded _).trans_le (monotone_rank h))
  · intro n j c past rows eligible
    let cell (t : Row (b j)) : Host := (d j (toLex (code j c, t))).val
    have inc : StrictMono cell := fun _ _ h => hd j (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩))
    let cuts : Fin n ⊕ Fin (n+1) → Set Host :=
      Sum.elim (fun i => neighborSection G (A j) (past i).val)
        (fun i => highCenters G A b j (rows i))
    have hs (u : Fin n ⊕ Fin (n+1)) :
        typeLT (cuts u) < ω ^ (ω ^ (2 : ℕ) * (b j : Ordinal)) := by
      cases u with
      | inl i => exact (eligible i).trans_eq (row_type (b j))
      | inr i => exact (allSmall j (rows i)).trans_eq (row_type (b j))
    obtain ⟨f, _, avoid⟩ := W19UniformRanks.avoidFinite cell inc (row_type (b j)) cuts hs Finset.univ
    let t := f (Classical.choice (tupleNonempty Alphabet (b j)))
    have mem : cell t ∈ A j := (d j (toLex (code j c, t))).property
    have out (u : Fin n ⊕ Fin (n+1)) : cell t ∉ cuts u := avoid _ u (Finset.mem_univ _)
    refine ⟨⟨cell t, Set.mem_iUnion.mpr ⟨j, mem⟩⟩, ⟨t, rfl⟩, ?_, ?_⟩
    · exact fun i edge => out (Sum.inl i) ⟨mem, edge⟩
    · exact fun i => lt_of_not_ge (fun h => out (Sum.inr i) ⟨mem, h⟩)

end
end W97AdaptiveCuts
