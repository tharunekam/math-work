module

public import A350417SmallChecks
public import A350417PackedCalendar
public import A350417Atlas

@[expose] public section

/-! The exact numerical target remaining after the first twenty unconditional
reference checks. Every catalog is filtered by both width and residual height.
The final theorem is conditional on actual checked evaluations for 21..61. -/

namespace A350417

def approved (n H : Nat) : Event.Numeric.Catalog :=
  (Event.layoutCases.filter (fun c => decide (c.1 = n ∧ c.2.1 = H))).map
    (fun c => c.2.2.map Event.encodeBatch)

theorem mem_approved {n H : Nat} {trace : List Event.Batch} :
    trace.map Event.encodeBatch ∈ approved n H ↔
      (n, H, trace) ∈ Event.layoutCases := by
  constructor
  · intro h
    obtain ⟨⟨m, K, other⟩, hfilter, heq⟩ := List.mem_map.mp h
    obtain ⟨hcase, htest⟩ := List.mem_filter.mp hfilter
    have same := @of_decide_eq_true _ _ htest
    obtain ⟨rfl, rfl⟩ := same
    have ht : other = trace :=
      (List.map_inj_right (fun _ _ h => Event.encodeBatch_injective h)).mp heq
    simpa only [ht] using hcase
  · intro h
    apply List.mem_map.mpr
    refine ⟨(n, H, trace), ?_, rfl⟩
    exact List.mem_filter.mpr ⟨h, by simp⟩

def packedInitialCheck (n H : Nat) (atlas : Nat → List (Nat × Nat)) : Bool :=
  Event.Numeric.check atlas n H (n + 1) 0 n
    (Event.sideMask ((Finset.range n).erase 0)) 0 (approved n H)

theorem packedInitialCheck_sound {n H : Nat}
    (spec : Event.CalendarSpec n H) {atlas : Nat → List (Nat × Nat)}
    (complete : Event.atlasCovers n spec.sizeCode atlas)
    (initial : spec.ok 0 n (fun _ => 0))
    (empty : spec.pack 0 (fun _ => 0) = 0)
    (checked : packedInitialCheck n H atlas = true)
    {trace : List Event.Batch}
    (run : Event.EventRun H 0 n ((Finset.range n).erase 0) (fun _ => 0) trace) :
    (n, H, trace) ∈ Event.layoutCases := by
  have bounds : ∀ s ∈ (Finset.range n).erase 0, 0 < s ∧ s < n := by
    intro s hs
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hs
    have hlt := Finset.mem_range.mp hm
    omega
  have mask : Event.coversMask ((Finset.range n).erase 0)
      (Event.sideMask ((Finset.range n).erase 0)) := by
    intro s hs
    exact (Event.sideMask_bit _ _).mpr hs
  have hcheck : Event.Numeric.check atlas n H (n+1) 0 n
      (Event.sideMask ((Finset.range n).erase 0)) (spec.pack 0 (fun _ => 0))
      (approved n H) = true := by
    rw [empty]
    exact checked
  exact mem_approved.mp
    (Event.packedCheck_sound spec complete bounds mask initial hcheck run)

def fullAtlas (n : Nat) (F : Nat) : List (Nat × Nat) :=
  Event.Numeric.entries (min (n-1) F) F

def packedCheck (n : Nat) : Bool :=
  packedInitialCheck n (Lower.listedHeight n + 1 - n) (fullAtlas n)

theorem initial_mask_eq {n : Nat} (hn : 1 ≤ n ∧ n ≤ 61) :
    Event.sideMask ((Finset.range n).erase 0) = 2^n - 2 := by
  have geometric (k : Nat) : (∑ s ∈ Finset.range k, 2^s) + 1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hz : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have erased := Finset.sum_erase_add (Finset.range n) (fun s : Nat => 2^s) hz
  have total := geometric n
  rw [Event.sideMask_sum]
  simp only [pow_zero] at erased
  omega

theorem approved_empty_small {n : Nat} (hn : 1 ≤ n ∧ n ≤ 33) :
    approved n (Lower.listedHeight n + 1 - n) = [] := by
  have checked : (List.range 33).all (fun k => decide
      (approved (k+1) (Lower.listedHeight (k+1) + 1 - (k+1)) = [])) = true := by
    decide +kernel
  have hm : n-1 ∈ List.range 33 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checked (n-1) hm
  have hp := @of_decide_eq_true _ _ h
  simpa only [Nat.sub_add_cancel hn.1] using hp

theorem packedCheck_empty_eq {n : Nat} (hn : 1 ≤ n ∧ n ≤ 33) :
    packedCheck n = Event.Numeric.check
      (fun F => Event.Numeric.entries (min (n-1) F) F)
      n (Lower.listedHeight n + 1 - n) (n+1) 0 n (2^n-2) 0 [] := by
  unfold packedCheck packedInitialCheck fullAtlas
  rw [initial_mask_eq ⟨hn.1, by omega⟩, approved_empty_small hn]

theorem packedCheck_sound {n : Nat} (small : n < 64)
    (checked : packedCheck n = true) {trace : List Event.Batch}
    (run : Event.EventRun (Lower.listedHeight n + 1 - n) 0 n
      ((Finset.range n).erase 0) (fun _ => 0) trace) :
    (n, Lower.listedHeight n + 1 - n, trace) ∈ Event.layoutCases := by
  apply packedInitialCheck_sound (Event.concreteCalendar small) _
    (Event.CalOK.initial n) (Event.packCal_zero n 0) checked run
  change Event.atlasCovers n Event.sizeCal (fullAtlas n)
  intro F S bounds total
  simpa only [Event.sizeCal, fullAtlas] using
    (Event.entries_complete (n := n) F S bounds total)

private theorem referenceCheck_trace {n : Nat} (checked : referenceCheck n = true)
    {trace : List Event.Batch}
    (run : Event.EventRun (Lower.listedHeight n + 1 - n) 0 n
      ((Finset.range n).erase 0) (fun _ => 0) trace) :
    (n, Lower.listedHeight n + 1 - n, trace) ∈ Event.layoutCases := by
  have bounds : ∀ s ∈ (Finset.range n).erase 0, 0 < s ∧ s ≤ n-1 := by
    intro s hs
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hs
    have hlt := Finset.mem_range.mp hm
    omega
  have h := Event.verifyRuns_sound (rev := []) bounds checked run
  have hp := @of_decide_eq_true _ _ h
  simpa only [List.reverse_nil, List.nil_append] using hp

def RemainingPackedChecks : Prop :=
  ∀ n : Nat, 21 ≤ n ∧ n ≤ 61 → packedCheck n = true

theorem complete_enumeration_of_remaining_packed_checks (remaining : RemainingPackedChecks) :
    EventEnumerationComplete := by
  intro n hn trace run
  by_cases small : n ≤ 20
  · exact referenceCheck_trace (referenceChecks_through_20 ⟨hn.1, small⟩) run
  · exact packedCheck_sound (by omega) (remaining n ⟨by omega, hn.2⟩) run

theorem all_source_maxima_of_remaining_packed_checks (remaining : RemainingPackedChecks) :
    AllSourceMaxima :=
  all_source_maxima_of_complete_enumeration
    (complete_enumeration_of_remaining_packed_checks remaining)

#print axioms mem_approved
#print axioms packedInitialCheck_sound
#print axioms packedCheck_sound
#print axioms all_source_maxima_of_remaining_packed_checks

end A350417
