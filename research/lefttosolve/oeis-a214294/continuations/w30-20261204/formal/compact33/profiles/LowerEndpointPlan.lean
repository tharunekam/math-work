import LowerEndpointBridge

set_option maxHeartbeats 1000000

/-! A finite closed predecessor path. Zero-width edges are weighted chart
inclusions, positive widths use the actual physical band checker.
The caller supplies a column mask accessor and proves that it represents
the inherited upper occupancy. Every source seed and transition is checked. -/
namespace CapDP.LowerEndpoint
open OMA.S_oeis_a214294 Packing33Pilot
open CapDP.LowerTransfer

def maskRows (m : Nat) : Finset Nat :=
  (Finset.range 17).filter fun r => m.testBit r = true

theorem maskRows_pre (F : Family) (rev : Bool) (m : Nat → Nat)
    (same : ∀ c, c < LowerPhysical.width rev + 2 → m c = CapDP.BitTransfer.encode (LowerPhysical.pre F rev c)) (c : Nat) (bound : c < LowerPhysical.width rev + 2) :
    maskRows (m c) = LowerPhysical.pre F rev c := by
  ext r
  rw [maskRows, Finset.mem_filter, same c bound, CapDP.BitTransfer.bit_encode]
  exact ⟨And.right, fun hr => ⟨(Finset.mem_filter.mp hr).1, hr⟩⟩

def maskPad (m : Nat → Nat) (j w r : Nat) : Nat :=
  CapDP.BitTransfer.encode ((Finset.range (w+2)).filter fun x =>
    2 ≤ x ∧ (m (j+x)).testBit r = true)

theorem maskPad_eq (F : Family) (rev : Bool) (m : Nat → Nat)
    (same : ∀ c, c < LowerPhysical.width rev + 2 → m c = CapDP.BitTransfer.encode (LowerPhysical.pre F rev c))
    (j w r : Nat) (within : j+w ≤ LowerPhysical.width rev) :
    maskPad m j w r = CapDP.BitTransfer.encode (LowerBandChart.padCells F rev j w r) := by
  unfold maskPad
  congr 1
  ext x
  simp only [LowerBandChart.padCells, LowerBandChart.overlay, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨hx,ge,bit⟩
    have bound : j+x < LowerPhysical.width rev + 2 := by omega
    rw [same _ bound, CapDP.BitTransfer.bit_encode] at bit
    exact ⟨⟨hx,bit⟩,ge⟩
  · rintro ⟨⟨hx,bit⟩,ge⟩
    have bound : j+x < LowerPhysical.width rev + 2 := by omega
    refine ⟨hx,ge,?_⟩
    rw [same _ bound, CapDP.BitTransfer.bit_encode]
    exact bit

def planCheck (t : Access) (cap limit : Nat) (m : Nat → Nat) (dst : Nat) :
    List (Nat × Nat) → Nat → Nat → Bool
  | [],j,src => decide (j = limit ∧ src = dst)
  | (w,next)::rest,j,src =>
    if w = 0 then
      rootIncludes t cap 17 src next && planCheck t cap limit m dst rest j next
    else
      (decide (j+w ≤ limit) &&
        LowerBand.Shared.check t w cap (stagesFrom w (maskPad m j w) 17 0)
          [LowerBand.initial src next]) &&
        planCheck t cap limit m dst rest (j+w) next

theorem plan_sound {F : Family} (h : IsPacking 33 F) (rev : Bool)
    (t : Access) (cap : Nat) (m : Nat → Nat)
    (same : ∀ c, c < LowerPhysical.width rev + 2 → m c = CapDP.BitTransfer.encode (LowerPhysical.pre F rev c))
    (dst : Nat) (steps : List (Nat × Nat)) (j src : Nat)
    (pass : planCheck t cap (LowerPhysical.width rev) m dst steps j src = true)
    (prev : Chart t src cap (word (LowerPhysical.state h rev j) 17 0)
      (LowerPhysical.coreCost F rev j 0)) :
    Chart t dst cap (word (LowerPhysical.state h rev (LowerPhysical.width rev)) 17 0)
      (LowerPhysical.coreCost F rev (LowerPhysical.width rev) 0) := by
  induction steps generalizing j src with
  | nil =>
    simp only [planCheck, decide_eq_true_eq] at pass
    obtain ⟨pos, root⟩ := pass
    rw [← pos, ← root]
    exact prev
  | cons step rest ih =>
    rcases step with ⟨w,next⟩
    by_cases zero : w = 0
    · subst w
      simp only [planCheck, if_pos rfl, Bool.and_eq_true] at pass
      have carried := chart_transport (word_length (LowerPhysical.state h rev j) 17 0)
        pass.1 prev
      exact ih j next pass.2 carried
    · simp only [planCheck, if_neg zero, Bool.and_eq_true, decide_eq_true_eq] at pass
      obtain ⟨⟨within, band⟩, tail⟩ := pass
      have stageEq := stageList_from F rev j w 17 0 (maskPad m j w)
        (fun r => maskPad_eq F rev m same j w r within)
      have actualPass : LowerBand.Shared.check t w cap
          (LowerBandChart.stageList F rev j w 17 0) [LowerBand.initial src next] = true := by
        rw [stageEq]
        exact band
      have carried : Chart t next cap (word (LowerPhysical.state h rev (j+w)) 17 0)
          (LowerPhysical.coreCost F rev (j+w) 0) :=
        extend_chart h rev j w within t cap src next prev actualPass
      exact ih (j+w) next tail carried

def pathCheck (t : Access) (cap limit : Nat) (m : Nat → Nat)
    (seed dst : Nat) (steps : List (Nat × Nat)) : Bool :=
  decide (value t (word ⟨maskRows (m 0),maskRows (m 1)⟩ 17 0) seed = (1,0)) &&
    planCheck t cap limit m dst steps 0 seed

theorem path_sound {F : Family} (h : IsPacking 33 F) (rev : Bool)
    (t : Access) (cap : Nat) (m : Nat → Nat)
    (same : ∀ c, c < LowerPhysical.width rev + 2 → m c = CapDP.BitTransfer.encode (LowerPhysical.pre F rev c))
    (seed dst : Nat) (steps : List (Nat × Nat))
    (pass : pathCheck t cap (LowerPhysical.width rev) m seed dst steps = true) :
    Chart t dst cap (word (LowerPhysical.state h rev (LowerPhysical.width rev)) 17 0)
      (LowerPhysical.coreCost F rev (LowerPhysical.width rev) 0) := by
  simp only [pathCheck, Bool.and_eq_true, decide_eq_true_eq] at pass
  have initial := pass.1
  rw [maskRows_pre F rev m same 0 (by cases rev <;> decide),
    maskRows_pre F rev m same 1 (by cases rev <;> decide)] at initial
  exact plan_sound h rev t cap m same dst steps 0 seed pass.2
    (registered_seed h rev t seed cap initial)

end CapDP.LowerEndpoint
