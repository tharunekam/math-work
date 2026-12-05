/- SPDX-License-Identifier: Apache-2.0 -/
import W19RankSparsify
import W19CofinalSparseRows

namespace W97CubicRowRankGap
open Ordinal Set Erdos591Proof W97CubicForwardProfiles
noncomputable section

private abbrev rank (n : ℕ) : Ordinal.{0} := typeLT (Row n)

private theorem row_product (k b : ℕ) :
    typeLT (Row k ×ₗ Row b) = rank (b+k) := by
  calc typeLT (Row k ×ₗ Row b) = rank b * rank k := lexProductType
       _ = (typeLT Alphabet)^b * (typeLT Alphabet)^k :=
         congrArg₂ (· * ·) (tupleType Alphabet b) (tupleType Alphabet k)
       _ = (typeLT Alphabet)^(b+k) := (pow_add _ b k).symm
       _ = rank (b+k) := (tupleType Alphabet (b+k)).symm

private theorem rank_mono {n m : ℕ} (h : n ≤ m) : rank n ≤ rank m := by
  have hpos : 0 < typeLT Alphabet := zero_lt_one.trans (one_lt_two.trans_le Fact.out)
  calc rank n = (typeLT Alphabet)^n := tupleType Alphabet n
       _ ≤ (typeLT Alphabet)^m := by
         simpa only [opow_natCast] using
           (opow_le_opow_right hpos (show (n : Ordinal) ≤ (m : Ordinal) from Nat.cast_le.mpr h))
       _ = rank m := (tupleType Alphabet m).symm

/-- The section includes only neighbors in the selected destination piece. -/
abbrev neighborSection (G : SimpleGraph Host) (A : Set Host) (x : Host) : Set Host :=
  {y | y ∈ A ∧ G.Adj x y}

private theorem thin_row (G : SimpleGraph Host) (A : ℕ → Set Host) (j b k : ℕ)
    (room : rank (b+k) ≤ typeLT (A j))
    (small : ∀ i, i ≠ j → ∀ x ∈ A i, typeLT (neighborSection G (A j) x) < rank b) :
    ∃ f : Row k → Host, StrictMono f ∧ range f ⊆ A j ∧
      ∀ i, i ≠ j → ∀ x ∈ A i, (range f ∩ neighborSection G (A j) x).Finite := by
  classical
  letI : Countable (Row k) := tupleCountable Alphabet k
  letI : Nonempty (Row b) := tupleNonempty Alphabet b
  obtain ⟨d,hd⟩ := Erdos591Proof.fit (X := Row k ×ₗ Row b) (Y := A j)
    ((row_product k b).le.trans room)
  let e (z : Row k ×ₗ Row b) : Host := (d z).val
  have he : StrictMono e := fun _ _ h => hd h
  obtain ⟨q,hq⟩ := exists_surjective_nat Host
  let cut (n : ℕ) : Set Host := if ∃ i, i ≠ j ∧ q n ∈ A i then
    neighborSection G (A j) (q n) else ∅
  let exponent : Ordinal.{0} := ω ^ (2 : ℕ) * (b : Ordinal)
  have cell_type : rank b = ω ^ exponent := row_type b
  have hcut (n : ℕ) : typeLT (cut n) < ω ^ exponent := by
    by_cases h : ∃ i, i ≠ j ∧ q n ∈ A i
    · obtain ⟨i,hij,hx⟩ := h
      have eq : cut n = neighborSection G (A j) (q n) := if_pos ⟨i,hij,hx⟩
      rw [eq,← cell_type]
      exact small i hij _ hx
    · have eq : cut n = ∅ := if_neg h
      rw [eq,show typeLT (∅ : Set Host) = 0 from type_eq_zero_of_empty _]
      exact opow_pos _ omega0_pos
  obtain ⟨f,hf,cells,limited⟩ := W97RankSparsify.sparsify e he cell_type cut hcut
  refine ⟨f,hf,?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    obtain ⟨v,eq⟩ := cells u
    rw [eq]
    exact (d (toLex (u,v))).property
  · intro i hij x hx
    obtain ⟨n,rfl⟩ := hq x
    have eq : cut n = neighborSection G (A j) (q n) := if_pos ⟨i,hij,hx⟩
    simpa only [eq] using limited n

/-- Outside the selected union each vertex is joined to every distinct vertex. -/
private def fillOutside (G : SimpleGraph Host) (U : Set Host) : SimpleGraph Host where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ (x ∉ U ∨ y ∉ U))
  symm.symm x y h := by
    rcases h with h | ⟨hne,ho⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm,ho.symm⟩
  loopless.irrefl x h := by
    rcases h with h | h
    · exact h.ne rfl
    · exact h.1 rfl

private theorem inside_adj {G : SimpleGraph Host} {U : Set Host} {x y : Host}
    (hx : x ∈ U) (hy : y ∈ U) (h : (fillOutside G U).Adj x y) : G.Adj x y := by
  rcases h with h | ⟨_,ho⟩
  · exact h
  · exact (ho.elim (fun hn => hn hx) (fun hn => hn hy)).elim

/-- A destination-dependent neighborhood bound leaves an independent copy of
the cubic host inside the selected union whenever the remaining row exponents
are unbounded. There is no ordering or disjointness requirement on the pieces. -/
theorem independent_of_row_rank_gap (G : SimpleGraph Host) (A : ℕ → Set Host)
    (b k : ℕ → ℕ) (unbounded : ∀ n, ∃ j, n ≤ k j)
    (room : ∀ j, typeLT (Row (b j + k j)) ≤ typeLT (A j))
    (within : ∀ j, G.IsIndepSet (A j))
    (small : ∀ i j, i ≠ j → ∀ x ∈ A i, typeLT (neighborSection G (A j) x) < typeLT (Row (b j))) :
    ∃ S : Set Host, S ⊆ (⋃ j, A j) ∧ G.IsIndepSet S ∧ typeLT S = target := by
  classical
  choose f hf sub limited using fun j : ℕ => thin_row G A j (b j) (k j) (room j)
    (fun i hij => small i j hij)
  let B (j : ℕ) : Set Host := range (f j)
  let U : Set Host := ⋃ j, A j
  have inU (j : ℕ) {x : Host} (hx : x ∈ B j) : x ∈ U := Set.mem_iUnion.mpr ⟨j,sub j hx⟩
  have mass (n : ℕ) : ∃ j, rank n ≤ typeLT (B j) := by
    obtain ⟨j,hj⟩ := unbounded n
    let e (u : Row (k j)) : B j := ⟨f j u,u,rfl⟩
    have he : StrictMono e := fun _ _ h => hf j h
    exact ⟨j,(rank_mono hj).trans (W19NeighborhoodPruning.monoBound e he)⟩
  have wi (j : ℕ) : (fillOutside G U).IsIndepSet (B j) := by
    intro x hx y hy hne edge
    exact within j (sub j hx) (sub j hy) hne (inside_adj (inU j hx) (inU j hy) edge)
  have bt (i j : ℕ) (hij : i ≠ j) (x : Host) (hx : x ∈ B i) :
      {y : Host | y ∈ B j ∧ (fillOutside G U).Adj x y}.Finite := by
    apply (limited j i hij x (sub i hx)).subset
    rintro y ⟨hy,edge⟩
    exact ⟨hy,sub j hy,inside_adj (inU i hx) (inU j hy) edge⟩
  obtain ⟨S,ind,full⟩ := W97CofinalSparseRows.independent_of_cofinal_sparse_rows
    (fillOutside G U) B mass wi bt
  refine ⟨S,?_,fun x hx y hy hne edge => ind hx hy hne (Or.inl edge),full⟩
  have omega_le : (ω : Ordinal.{0}) ≤ target :=
    (opow_one ω).symm.le.trans (opow_le_opow_right omega0_pos
      (Order.one_le_iff_pos.mpr (pow_pos omega0_pos (3 : ℕ))))
  obtain ⟨z,hz⟩ := Erdos591Proof.fit (X := ℕ) (Y := S) (type_nat_lt.le.trans (omega_le.trans full.ge))
  intro x hx
  by_contra hout
  have only (y : S) : y.val = x := by
    by_contra diff
    exact ind y.property hx diff (Or.inr ⟨diff,Or.inr hout⟩)
  exact (hz Nat.zero_lt_one).ne (Subtype.ext ((only (z 0)).trans (only (z 1)).symm))

end
end W97CubicRowRankGap
