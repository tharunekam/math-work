/- SPDX-License-Identifier: Apache-2.0 -/
import W19CubicForwardProfiles
import Mathlib.Data.Set.Finite.Lattice

namespace W97CofinalSparseRows
open Ordinal Set Erdos591Proof W97CubicForwardProfiles
noncomputable section

/-- A countable choice of one point per cell avoids finitely many exceptional
parameters for each previously chosen point. The enumeration is only for
making choices; it imposes no condition on the order of the cells. -/
private theorem transversal {I V : Type} [Countable I] [Nonempty I] (G : SimpleGraph V)
    (cell : I → ℕ → V)
    (finite : ∀ i k j, {l : ℕ | G.Adj (cell i k) (cell j l)}.Finite) :
    ∃ p : I → ℕ, ∀ i j, ¬ G.Adj (cell i (p i)) (cell j (p j)) := by
  classical
  obtain ⟨q,hq⟩ := exists_surjective_nat I
  choose slot hslot using hq
  have bounded (i k j : ℕ) : ∃ N : ℕ, ∀ l, G.Adj (cell (q i) k) (cell (q j) l) → l < N := by
    obtain ⟨M,hM⟩ := (finite (q i) k (q j)).bddAbove
    exact ⟨M+1, fun l h => Nat.lt_succ_of_le (hM h)⟩
  choose cut hcut using bounded
  let budget : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0)
    (fun i old j => max (old j) (cut i (old i) j))
  have mono (a b j : ℕ) (hab : a ≤ b) : budget a j ≤ budget b j := by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (Nat.le_max_left _ _)
  let p (n : ℕ) := budget n n
  have noEdge (i j : ℕ) (h : i < j) :
      ¬ G.Adj (cell (q i) (p i)) (cell (q j) (p j)) := by
    intro edge
    exact (not_lt_of_ge ((Nat.le_max_right (budget i j) _).trans (mono (i+1) j j h)))
      (hcut i (p i) j (p j) edge)
  refine ⟨fun x => p (slot x), ?_⟩
  intro x y edge
  have e : G.Adj (cell (q (slot x)) (p (slot x))) (cell (q (slot y)) (p (slot y))) := by
    simpa only [hslot] using edge
  rcases lt_trichotomy (slot x) (slot y) with h | h | h
  · exact noEdge _ _ h e
  · rw [h] at e
    exact e.ne rfl
  · exact noEdge _ _ h e.symm

/-- Enlarging the target word length once leaves room for an omega-block
at every position in the original row. -/
theorem omega_cells_fit (n : ℕ) : typeLT (Row n ×ₗ ℕ) ≤ typeLT (Row (n+1)) := by
  have expo : (1 : Ordinal.{0}) ≤ ω ^ (2 : ℕ) :=
    Order.one_le_iff_pos.mpr (pow_pos omega0_pos _)
  have alphabet : (ω : Ordinal.{0}) ≤ typeLT Alphabet := by
    rw [heightTwoOrderType]
    exact (opow_one ω).symm.le.trans (opow_le_opow_right omega0_pos expo)
  calc
    typeLT (Row n ×ₗ ℕ) = ω * typeLT (Row n) := by rw [lexProductType,type_nat_lt]
    _ ≤ (typeLT Alphabet) * typeLT (Row n) := mul_le_mul_left alphabet _
    _ = typeLT (Row (n+1)) := by rw [tupleType,tupleType,pow_succ']

/-- Cofinal row pieces, independent internally and with finite degrees toward
each other piece, contain an independent subset of the first three-summand
ordinal's full order type. The pieces need not occupy successive intervals. -/
theorem independent_of_cofinal_sparse_rows (G : SimpleGraph Host) (A : ℕ → Set Host)
    (cofinal : ∀ n, ∃ j, typeLT (Row n) ≤ typeLT (A j))
    (within : ∀ j, G.IsIndepSet (A j))
    (between : ∀ i j, i ≠ j → ∀ x ∈ A i, {y : Host | y ∈ A j ∧ G.Adj x y}.Finite) :
    ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target := by
  classical
  choose idx hi using fun n : ℕ => cofinal (n+1)
  choose f hf using fun n : ℕ => Erdos591Proof.fit ((omega_cells_fit n).trans (hi n))
  let cell (w : Host) (k : ℕ) : Host := (f w.len (toLex (w.letters,k))).val
  have mem (w : Host) (k : ℕ) : cell w k ∈ A (idx w.len) := (f _ _).property
  have injective (w : Host) : Function.Injective (cell w) := by
    intro k l eq
    have h := (hf w.len).injective (show f w.len (toLex (w.letters,k)) =
      f w.len (toLex (w.letters,l)) from Subtype.ext eq)
    exact congrArg (fun t : Row w.len ×ₗ ℕ => (ofLex t).2) h
  have sparse (u : Host) (k : ℕ) (w : Host) :
      {l : ℕ | G.Adj (cell u k) (cell w l)}.Finite := by
    by_cases same : idx u.len = idx w.len
    · apply Set.finite_empty.subset
      intro l edge
      change G.Adj (cell u k) (cell w l) at edge
      have hmem : cell u k ∈ A (idx w.len) := same ▸ mem u k
      exact False.elim ((within _ hmem (mem w l) edge.ne) edge)
    · let e : ℕ ↪ Host := ⟨cell w,injective w⟩
      have hx := between _ _ same (cell u k) (mem u k)
      exact (hx.preimage_embedding e).subset (fun l h => ⟨mem w l,h⟩)
  obtain ⟨p,ind⟩ := transversal G cell sparse
  let S : Set Host := Set.range (fun w : Host => cell w (p w))
  refine ⟨S, ?_, le_antisymm ((type_set_le S).trans host_type.le) ?_⟩
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ _
    exact ind u v
  · rw [← host_type,Word.orderType]
    have hb : 1 < typeLT Alphabet := one_lt_two.trans_le Fact.out
    apply ((isNormal_opow hb).le_iff_forall_le isSuccLimit_omega0).mpr
    intro t ht
    obtain ⟨n,rfl⟩ := lt_omega0.mp ht
    let embed (x : Row n) : S := ⟨cell (point n x) (p (point n x)), point n x,rfl⟩
    have hm : StrictMono embed := by
      intro x y h
      exact hf n (Prod.Lex.lt_iff.mpr (Or.inl h))
    simpa only [opow_natCast,tupleType] using (W19NeighborhoodPruning.monoBound embed hm)

end
end W97CofinalSparseRows
