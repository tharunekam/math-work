import SingerCyclicLags
import EmptyArcLift
import PrimePowerIntervals

/-! Crop an ordered cyclic Sidon ruler at any actual gap. -/

namespace W91.CyclicGapInterval

open W91.SingerCyclicLags

variable {k M : ℕ} [NeZero k] [NeZero M]

/-- Every other label lies at least the first gap away along the clockwise arc.
This works both across residue zero and away from it. -/
theorem no_mark_inside {p : ZMod k → ZMod M} (hp : ordered p) (i : ZMod k)
    (d : ℕ) (hd₀ : 0 < d) (hd : d < distance p i 1) :
    p i+(d:ZMod M) ∉ Set.range p := by
  rintro ⟨u,hu⟩
  let j := (u-i).val
  have hj : j < k := (u-i).val_lt
  have hidx : i+(j:ZMod k)=u := by
    dsimp [j]
    rw [ZMod.natCast_zmod_val,add_comm,sub_add_cancel]
  have hdM : d < M := hd.trans (ZMod.val_lt _)
  have hnat : distance p i j=d := by
    unfold distance
    rw [hidx,hu,add_comm (p i) (d:ZMod M),add_sub_cancel_right,ZMod.val_natCast_of_lt hdM]
  have hj₀ : 0 < j := by
    by_contra! h
    have hz : j=0 := by omega
    rw [hz] at hnat
    simp [distance] at hnat
    omega
  have hfirst : distance p i 1 ≤ distance p i j := by
    rw [distance_eq_sum_gaps hp i j hj]
    have hh := Finset.single_le_sum (f := fun h : ℕ => distance p (i+(h:ZMod k)) 1)
      (fun h _ => Nat.zero_le _) (Finset.mem_range.mpr hj₀)
    simpa only [Nat.cast_zero,add_zero] using hh
  omega

/-- A spacing of G sites contains G−1 strictly interior, hence unoccupied,
sites. The complement translates to [1,M−(G−1)], retaining both marked ends. -/
theorem crop_at_gap (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    {p : ZMod k → ZMod M} (hp : ordered p) (he : Set.range p=(S : Set (ZMod M)))
    (i : ZMod k) :
    S.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-(distance p i 1-1))) := by
  let G := distance p i 1
  have hGM : G < M := ZMod.val_lt _
  apply W38.SingerWindows.full_ruler_from_empty_arc S hs (G-1) (by omega) (p i+1)
  intro h hh hmem
  have hempty := no_mark_inside hp i (h+1) (by omega) (by change h+1<G; omega)
  apply hempty
  rw [he]
  have ht : (p i+1)+(h:ZMod M)=p i+((h+1:ℕ):ZMod M) := by
    rw [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod M)]
  rwa [← ht]

/-- The strict ratio supplies a floor of empty sites, with no extra lost endpoint. -/
theorem ratio_crop (S : Finset (ZMod M)) (hc : S.card=k) (hs : IsSidon (S : Set (ZMod M)))
    {p : ZMod k → ZMod M} (hp : ordered p) (he : Set.range p=(S : Set (ZMod M)))
    (i : ZMod k) (h : 15001*M < 10000*k*distance p i 1) :
    k ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (M-15001*M/(10000*k))) := by
  have hn : 0 < 10000*k := Nat.mul_pos (by decide) (NeZero.pos k)
  have hfloor : 15001*M/(10000*k) < distance p i 1 :=
    (Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm (distance p i 1)] using h)
  have hcrop := crop_at_gap S hs hp he i
  rw [hc] at hcrop
  exact hcrop.trans (W38.PrimePowerIntervals.max_interval_mono (by omega))

end W91.CyclicGapInterval
