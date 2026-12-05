/- SPDX-License-Identifier: Apache-2.0 -/
import W19CofinalSparseRows
import W19PinningSuccessor

/-! Cubic-host analogue of W19CofinalRowBlocks.full_iff. Word length has
ordered fibers. Bounding every slice of a set by a smaller principal
ordinal prevents that set from having the full word order type. -/
namespace W97CubicCofinalSlices
open Ordinal Set Erdos591Proof W97CubicForwardProfiles
noncomputable section

abbrev piece (S : Set Host) (i : ℕ) := {x : Row i // point i x ∈ S}
private abbrev fiber (S : Set Host) (i : ℕ) := {x : S // x.val.len = i}

private theorem fiber_le_piece (S : Set Host) (i : ℕ) :
    typeLT (fiber S i) ≤ typeLT (piece S i) := by
  have existsLetter (x : fiber S i) : ∃ y : Row i, point i y = x.val.val := by
    obtain ⟨⟨⟨j,z⟩,hz⟩,eq⟩ := x
    change j=i at eq
    subst j
    exact ⟨z,rfl⟩
  let y (x : fiber S i) := Classical.choose (existsLetter x)
  have hy (x : fiber S i) : point i (y x) = x.val.val := Classical.choose_spec (existsLetter x)
  let e (x : fiber S i) : piece S i := ⟨y x,(hy x).symm ▸ x.val.property⟩
  apply W19NeighborhoodPruning.monoBound e
  intro x z hxz
  change y x < y z
  apply (point_mono i).lt_iff_lt.mp
  rw [hy,hy]
  exact hxz

private abbrev rank (n : ℕ) : Ordinal.{0} := typeLT (Row n)
private abbrev sliceRank (S : Set Host) (n : ℕ) : Ordinal.{0} := typeLT (piece S n)

private theorem rank_eq (n : ℕ) :
    rank n = (typeLT Alphabet) ^ (n : Ordinal.{0}) :=
  (tupleType Alphabet n).trans (opow_natCast (typeLT Alphabet) n).symm

private theorem fitPiece (S : Set Host) (n i : ℕ) (h : rank n ≤ sliceRank S i) :
    ∃ g : Row n → piece S i, StrictMono g :=
  Erdos591Proof.fit (X := Row n) (Y := piece S i) h

private theorem rank_strict : StrictMono rank := by
  intro i j hij
  rw [rank_eq i,rank_eq j]
  exact (opow_lt_opow_iff_right (one_lt_two.trans_le Fact.out)).mpr (Nat.cast_lt.mpr hij)

theorem late_slice (S : Set Host) (full : typeLT S = target) (n k : ℕ) :
    ∃ i ≥ k, typeLT (Row n) ≤ typeLT (piece S i) := by
  let m : ℕ := max n k + 1
  have high : ∃ i : ℕ, rank m ≤ sliceRank S i := by
    by_contra! low
    have mono : Monotone (fun x : S => x.val.len) := by
      intro x y hxy
      by_contra! h
      exact (not_lt_of_ge (show x.val ≤ y.val from hxy))
        ((Word.lt_iff _ _).mpr (Or.inl h))
    have bound := W19PinningSuccessor.type_le_of_monotone_small_fibers (V := S) (rank m)
      (by rw [show rank m = _ from row_type m]; exact opow_pos _ omega0_pos)
      (by rw [show rank m = _ from row_type m]; exact isPrincipal_add_omega0_opow _)
      (fun x : S => x.val.len) mono
      (fun i => (fiber_le_piece S i).trans_lt (low i))
    have below : rank m < target := by
      have hbase : 1 < typeLT Alphabet := one_lt_two.trans_le Fact.out
      have top : target = (typeLT Alphabet) ^ (ω : Ordinal) :=
        host_type.symm.trans (Word.orderType (X := Alphabet))
      rw [rank_eq m, top]
      exact (opow_lt_opow_iff_right hbase).mpr (natCast_lt_omega0 m)
    exact (not_lt_of_ge (full.ge.trans bound)) below
  obtain ⟨i,hi⟩ := high
  have sliceBound (j : ℕ) : sliceRank S j ≤ rank j := type_set_le _
  have hmi : m ≤ i := rank_strict.le_iff_le.mp (hi.trans (sliceBound i))
  have hnm : n ≤ m := (Nat.le_max_left _ _).trans (Nat.le_succ _)
  have hkm : k ≤ m := (Nat.le_max_right _ _).trans (Nat.le_succ _)
  exact ⟨i,hkm.trans hmi,(rank_strict.monotone hnm).trans hi⟩

/-- Simultaneously choose strictly increasing physical rows and an ordered
copy of the entire length-n block inside S in the nth chosen row. -/
theorem cofinal_copies (S : Set Host) (full : typeLT S = target) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ t : ∀ n, Row n → Row (f n),
      (∀ n, StrictMono (t n)) ∧ ∀ n x, point (f n) (t n x) ∈ S := by
  classical
  choose p bound big using late_slice S full
  let f : ℕ → ℕ := Nat.rec (p 0 0) (fun n prev => p (n+1) (prev+1))
  have inc : StrictMono f := strictMono_nat_of_lt_succ (fun n => bound (n+1) (f n+1))
  have fit (n : ℕ) : rank n ≤ sliceRank S (f n) := by
    cases n with
    | zero => exact big 0 0
    | succ n => exact big (n+1) (f n+1)
  choose e he using fun n : ℕ => fitPiece S n (f n) (fit n)
  exact ⟨f,inc,fun n x => (e n x).val,fun n _ _ h => he n h,
    fun n x => (e n x).property⟩

/-- A graph on the cubic host has a full independent set precisely when it
has internally independent pieces of unbounded block rank, in strictly
increasing physical rows, with finite degrees into each other piece. -/
theorem independent_iff_cofinal_sparse_rows (G : SimpleGraph Host) :
    (∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target) ↔
    ∃ (f : ℕ → ℕ) (A : ℕ → Set Host), StrictMono f ∧
      (∀ n, ∀ x ∈ A n, x.len = f n) ∧ (∀ n, typeLT (Row n) ≤ typeLT (A n)) ∧
      (∀ n, G.IsIndepSet (A n)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ A i, {y : Host | y ∈ A j ∧ G.Adj x y}.Finite := by
  constructor
  · rintro ⟨S,ind,full⟩
    obtain ⟨f,hf,t,ht,member⟩ := cofinal_copies S full
    let g (n : ℕ) (x : Row n) := point (f n) (t n x)
    let A (n : ℕ) := Set.range (g n)
    have sub (n : ℕ) : A n ⊆ S := by
      rintro _ ⟨x,rfl⟩
      exact member n x
    refine ⟨f,A,hf,?_,?_,?_,?_⟩
    · rintro n _ ⟨x,rfl⟩
      rfl
    · intro n
      let e (x : Row n) : A n := ⟨g n x,x,rfl⟩
      exact W19NeighborhoodPruning.monoBound e (fun _ _ h => point_mono _ (ht n h))
    · intro n x hx y hy hne
      exact ind (sub n hx) (sub n hy) hne
    · intro i j _ x hx
      apply Set.finite_empty.subset
      intro y hy
      exact (ind (sub i hx) (sub j hy.1) hy.2.ne hy.2).elim
  · rintro ⟨f,A,_,_,mass,within,between⟩
    exact W97CofinalSparseRows.independent_of_cofinal_sparse_rows G A
      (fun n => ⟨n,mass n⟩) within between

end
end W97CubicCofinalSlices
