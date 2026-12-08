import TileCharges

open OMA.S_oeis_a214294
namespace PentominoSigned

def squareBoard (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n) ×ˢ (Finset.range n)

def packingHoles (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) :=
  squareBoard n \ F.biUnion id

theorem occupied_subset_board {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (pack : IsPacking n F) :
    F.biUnion id ⊆ squareBoard n := by
  intro p hp
  obtain ⟨s, hs, hps⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := pack.1 s hs
  change p ∈ (Finset.range 3).image (fun k => (i+2*a,j+k)) ∪
    (Finset.range 3).image (fun k => (i+k,j+2*b)) at hps
  rcases Finset.mem_union.mp hps with h | h
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change i+2*a<n; omega),
      Finset.mem_range.mpr (by change j+k<n; omega)⟩
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    have hk' := Finset.mem_range.mp hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change i+k<n; omega),
      Finset.mem_range.mpr (by change j+2*b<n; omega)⟩

theorem signed_board_holes {n : ℕ} {F : Finset (Finset (ℕ × ℕ))}
    (pack : IsPacking n F) (w : ℕ × ℕ → ℤ) :
    weight w (squareBoard n) = weight w (packingHoles n F) + ∑ t ∈ F, weight w t := by
  have partition := (Finset.sum_sdiff (f := w) (occupied_subset_board pack)).symm
  rw [Finset.sum_biUnion (f := w) pack.2] at partition
  exact partition

private theorem constant_defect {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (pack : IsPacking n F)
    {ι : Type*} (w : ι → (ℕ × ℕ) → ℤ) (base : ι)
    (flat : ∀ t ∈ F, ∀ r, weight (w r) t = weight (w base) t) :
    ∃ K : ℤ, ∀ r, weight (w r) (squareBoard n) = weight (w r) (packingHoles n F) + K := by
  refine ⟨∑ t ∈ F, weight (w base) t, ?_⟩
  intro r
  rw [signed_board_holes pack (w r)]
  exact congrArg (fun z : ℤ => weight (w r) (packingHoles n F) + z)
    (Finset.sum_congr rfl fun t ht => flat t ht r)

/-- Removing any disjoint packing shifts the three signed populations by
one integer independent of the residue. The two axes have separate shifts. -/
theorem signed_residue_defects {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (pack : IsPacking n F) :
    ∃ Krow Kcol : ℤ, ∀ r : Fin 3,
      weight (rowWeight r) (squareBoard n) = weight (rowWeight r) (packingHoles n F) + Krow ∧
      weight (colWeight r) (squareBoard n) = weight (colWeight r) (packingHoles n F) + Kcol := by
  obtain ⟨Kr, hr⟩ := constant_defect pack rowWeight 0 (by
    intro t ht r
    obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := pack.1 t ht
    exact (tile_row_weight i j a b ha hb r).trans (tile_row_weight i j a b ha hb 0).symm)
  obtain ⟨Kc, hc⟩ := constant_defect pack colWeight 0 (by
    intro t ht r
    obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := pack.1 t ht
    exact (tile_col_weight i j a b ha hb r).trans (tile_col_weight i j a b ha hb 0).symm)
  exact ⟨Kr, Kc, fun r => ⟨hr r, hc r⟩⟩

#print axioms signed_board_holes
#print axioms signed_residue_defects
end PentominoSigned
