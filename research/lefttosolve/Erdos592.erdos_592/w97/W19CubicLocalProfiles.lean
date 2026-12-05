/- SPDX-License-Identifier: Apache-2.0 -/
import W19CofinalSparseRows
import W19ProfileDiscrepancies

namespace W97CubicLocalProfiles

open Ordinal Set Erdos591Proof W97CubicForwardProfiles W97ProfileDiscrepancies
noncomputable section

private theorem cover_of_finite {X : Type*} {P : X → Prop} (h : {x | P x}.Finite) :
    FinitePred P := by
  classical
  exact ⟨h.toFinset.toList, fun _ hx => Finset.mem_toList.mpr (h.mem_toFinset.mpr hx)⟩

private theorem finite_of_cover {X : Type*} {P : X → Prop} (h : FinitePred P) :
    {x | P x}.Finite := by
  obtain ⟨L, hL⟩ := h
  exact L.finite_toSet.subset (fun x hx => hL x hx)

/-- A full piece of a positive-length word row avoids each finite list. -/
private theorem infinite_row_pieces (n : ℕ) : InfinitePieces (rowMass (n+1)) := by
  classical
  intro S large L
  have full : typeLT {x : Row (n+1) // S x} = typeLT (Row (n+1)) := large
  have hpos : (0 : Ordinal) < ((n+1 : ℕ) : Ordinal) := by exact_mod_cast Nat.zero_lt_succ n
  have hω : (ω : Ordinal) ≤ typeLT (Row (n+1)) := by
    rw [row_type]
    exact (opow_one ω).symm.le.trans (opow_le_opow_right omega0_pos
      (Order.one_le_iff_pos.mpr (mul_pos (pow_pos omega0_pos _) hpos)))
  by_contra bad
  have hfin : {x : Row (n+1) | S x}.Finite :=
    L.finite_toSet.subset (fun x hx => Classical.byContradiction (fun h => bad ⟨x, hx, h⟩))
  let fs : Fintype {x : Row (n+1) // S x} := hfin.fintype
  have hsmall : typeLT {x : Row (n+1) // S x} < ω :=
    (@Ordinal.type_fintype {x : Row (n+1) // S x} (· < ·) inferInstance fs).le.trans_lt
      (natCast_lt_omega0 _)
  exact (not_lt_of_ge (hω.trans full.ge)) hsmall

/-- On the cubic word host, finite forward template profiles modulo rowwise
finite errors force an independent set of the full order type. On the
reverse side only actual-blue, template-red exceptions need be finite.
All hypotheses on the template compare different physical word lengths. -/
theorem independent_of_locally_finite_forward_profiles
    (G : SimpleGraph Host) (free : G.CliqueFree 3)
    (T : ∀ i j, Row i → Row j → Prop)
    (m : ℕ → ℕ) (c : ∀ i, Row i → Fin (m i))
    (same : ∀ i j, i < j → ∀ x x' : Row i, c i x = c i x' → ∀ y,
      T i j x y ↔ T i j x' y)
    (forward : ∀ i j, i < j → ∀ x : Row i,
      {y : Row j | ¬ (T i j x y ↔ G.Adj (point i x) (point j y))}.Finite)
    (reverseExtra : ∀ i j, i < j → ∀ y : Row j,
      {x : Row i | G.Adj (point i x) (point j y) ∧ ¬ T i j x y}.Finite) :
    ∃ S : Set Host, G.IsIndepSet S ∧ typeLT S = target := by
  classical
  choose d hd ind using independent_blocks G free
  let X (n : ℕ) := Row (n+1)
  let slot (n : ℕ) := (n+1) + (n+1)
  let M (n : ℕ) := rowMass (n+1)
  let pt (i : ℕ) (x : X i) := point (slot i) (d (i+1) x)
  let E (i j : ℕ) (x : X i) (y : X j) := G.Adj (pt i x) (pt j y)
  let U (i j : ℕ) (x : X i) (y : X j) := T (slot i) (slot j) (d (i+1) x) (d (j+1) y)
  have increasing : StrictMono slot := by intro i j h; dsimp [slot]; omega
  have tri : ∀ i j k, i < j → j < k → ∀ x y z,
      E i j x y → E i k x z → E j k y z → False :=
    fun i j k _ _ x y z xy xz yz => free {pt i x, pt j y, pt k z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
  have hf i j (hij : i < j) (x : X i) :
      FinitePred (fun y => ¬ (U i j x y ↔ E i j x y)) := by
    let e : X j ↪ Row (slot j) := ⟨d (j+1), (hd _).injective⟩
    exact cover_of_finite ((forward _ _ (increasing hij) (d (i+1) x)).preimage_embedding e)
  have hr i j (hij : i < j) (y : X j) :
      FinitePred (fun x => E i j x y ∧ ¬ U i j x y) := by
    let e : X i ↪ Row (slot i) := ⟨d (i+1), (hd _).injective⟩
    exact cover_of_finite ((reverseExtra _ _ (increasing hij) (d (j+1) y)).preimage_embedding e)
  obtain ⟨B, fwd, back⟩ := locally_finite_selection X M U E tri infinite_row_pieces
    (fun i => m (slot i)) (fun i x => c (slot i) (d (i+1) x))
    (fun i j h x x' eq y => same _ _ (increasing h) _ _ eq (d (j+1) y)) hf hr
  let A (j : ℕ) : Set Host := pt (B.rows j) '' {x | B.piece j x}
  apply W97CofinalSparseRows.independent_of_cofinal_sparse_rows G A
  · intro n
    obtain ⟨j, hj⟩ := B.cofinal n
    let e (x : {x : X (B.rows j) // B.piece j x}) : A j := ⟨pt _ x.val, x.val, x.property, rfl⟩
    have hm : StrictMono e := fun _ _ h => point_mono _ (hd _ h)
    have full : typeLT {x : X (B.rows j) // B.piece j x} = typeLT (Row (B.rows j + 1)) :=
      B.large j
    have hn : n ≤ B.rows j + 1 := Nat.le_succ_of_le hj
    have hpos : 0 < typeLT Alphabet := zero_lt_one.trans (one_lt_two.trans_le Fact.out)
    have bound : typeLT (Row n) ≤ typeLT (Row (B.rows j+1)) := by
      calc typeLT (Row n) = (typeLT Alphabet) ^ n := tupleType Alphabet n
           _ ≤ (typeLT Alphabet) ^ (B.rows j+1) := by
             simpa only [opow_natCast] using
               (opow_le_opow_right hpos (show (n : Ordinal) ≤ ((B.rows j+1 : ℕ) : Ordinal) by
                 exact_mod_cast hn))
           _ = typeLT (Row (B.rows j+1)) := (tupleType Alphabet (B.rows j+1)).symm
    exact ⟨j, bound.trans (full.ge.trans (W19NeighborhoodPruning.monoBound e hm))⟩
  · intro j
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ _
    exact ind (B.rows j+1) x y
  · rintro i j ne _ ⟨x, hx, rfl⟩
    have cover : FinitePred (fun y => B.piece j y ∧ G.Adj (pt (B.rows i) x) (pt (B.rows j) y)) := by
      rcases lt_or_gt_of_ne ne with h | h
      · exact fwd i j h x hx
      · obtain ⟨L, hL⟩ := back j i h x hx
        exact ⟨L, fun y hy => hL y ⟨hy.1, hy.2.symm⟩⟩
    apply ((finite_of_cover cover).image (pt (B.rows j))).subset
    rintro _ ⟨⟨y, hy, rfl⟩, adj⟩
    exact ⟨y, ⟨hy, adj⟩, rfl⟩

end
end W97CubicLocalProfiles
