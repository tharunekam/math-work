import WindowApplication

namespace W38.SingerWindows

/-- Translate the complementary arc to an ordinary interval, retaining
every mark of a cyclic Sidon ruler. -/
theorem full_ruler_from_empty_arc {M : ℕ} [NeZero M]
    (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M))) (L : ℕ) (hL : L ≤ M)
    (t : ZMod M) (hgap : ∀ i : ℕ, i < L → t+(i : ZMod M) ∉ S) :
    S.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-L)) := by
  have hlow (z : ZMod M) (hz : z ∈ S) : L ≤ (z-t).val := by
    by_contra! hj
    apply hgap _ hj
    have he : t+((z-t).val : ZMod M) = z := by rw [ZMod.natCast_zmod_val]; abel
    rwa [he]
  apply le_trans _ (W38.WindowOscillation.window_count_le_extremum S hs (M-L) (by omega) (t+L))
  apply Finset.card_le_card_of_injOn (fun z : ZMod M => (z-t).val-L)
  · intro z hz
    change z ∈ S at hz
    have h₁ := hlow z hz
    have h₂ := (z-t).val_lt
    have hi : (z-t).val-L < M-L := by omega
    have he : L+((z-t).val-L) = (z-t).val := by omega
    have hz' : (t+(L : ZMod M))+(((z-t).val-L : ℕ) : ZMod M) = z := by
      calc
        _ = t+((L+((z-t).val-L) : ℕ) : ZMod M) := by rw [Nat.cast_add,add_assoc]
        _ = z := by rw [he,ZMod.natCast_zmod_val]; abel
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hz'.symm ▸ hz⟩
  · intro z hz y hy he
    have h₁ := hlow z hz
    have h₂ := hlow y hy
    change (z-t).val-L = (y-t).val-L at he
    have hv : (z-t).val = (y-t).val := by omega
    have he' : z-t = y-t := by
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod M)) hv
    simpa only [sub_add_cancel] using congrArg (fun x : ZMod M => x+t) he'

end W38.SingerWindows
