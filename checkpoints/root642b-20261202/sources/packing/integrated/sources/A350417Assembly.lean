module

public import A350417LowerShared
public import A350417Layout
public import A350417Vertical

@[expose] public section

/-! Integration of the checked constructive lower bounds with the checked
real-to-grid reduction. The final theorem is CONDITIONAL on all 61 grid
impossibility statements. Those upper bounds are separate, unfinished work;
this file does not claim the full original problem has been solved. -/

namespace A350417

theorem achievable_mono {n S T : Nat} (hST : S ≤ T)
    (hT : Achievable n T) : Achievable n S := by
  obtain ⟨tiles, p, hp, hnv⟩ := hT
  refine ⟨tiles, p, ?_, hnv⟩
  refine ⟨hp.inventory, hp.bounds, hp.above, hp.disjoint, ?_⟩
  intro i hi x hx y hy hyS
  have hcast : (S : ℝ) ≤ (T : ℝ) := by exact_mod_cast hST
  exact hp.filled i hi x hx y hy (lt_of_lt_of_le hyS hcast)

theorem listed_ge_width (n : Nat) (hn : 1 ≤ n ∧ n ≤ 61) :
    n ≤ Lower.listedHeight n := by
  have hall : (List.range 61).all (fun k =>
      decide (k+1 ≤ Lower.listedHeight (k+1))) = true := by
    decide +kernel
  have hm : n-1 ∈ List.range 61 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hall (n-1) hm
  simpa only [Nat.sub_add_cancel hn.1, decide_eq_true_eq] using h

def AllGridRejections : Prop :=
  ∀ n : Nat, 1 ≤ n ∧ n ≤ 61 →
    ¬ ∃ tiles, Event.GridPacking n (Lower.listedHeight n + 1 - n) tiles

def AllSourceMaxima : Prop :=
  ∀ n : Nat, 1 ≤ n ∧ n ≤ 61 →
    Achievable n (Lower.listedHeight n) ∧
      ∀ T : Nat, Achievable n T → T ≤ Lower.listedHeight n

def AllEventRunsRejected : Prop :=
  ∀ n : Nat, 1 ≤ n ∧ n ≤ 61 → ∀ trace : List Event.Batch,
    Event.EventRun (Lower.listedHeight n + 1 - n) 0 n
      ((Finset.range n).erase 0) (fun _ => 0) trace →
      Event.rejectLayout n (Lower.listedHeight n + 1 - n) trace = true

def EventEnumerationComplete : Prop :=
  ∀ n : Nat, 1 ≤ n ∧ n ≤ 61 → ∀ trace : List Event.Batch,
    Event.EventRun (Lower.listedHeight n + 1 - n) 0 n
      ((Finset.range n).erase 0) (fun _ => 0) trace →
      (n, Lower.listedHeight n + 1 - n, trace) ∈ Event.layoutCases

/-- The reference check to be discharged by the optimized, proved-equivalent
numerical implementation. A true result requires every terminal schedule to
belong to the already rejected list; exhaustion of fuel returns false. -/
def referenceCheck (n : Nat) : Bool :=
  Event.verifyRuns (n - 1) (Lower.listedHeight n + 1 - n)
    (fun trace => decide ((n, Lower.listedHeight n + 1 - n, trace) ∈ Event.layoutCases))
    (n + 1) 0 n ((Finset.range n).erase 0) (fun _ => 0) []

def AllReferenceChecks : Prop :=
  ∀ n : Nat, 1 ≤ n ∧ n ≤ 61 → referenceCheck n = true

theorem event_enumeration_of_reference_checks (checked : AllReferenceChecks) :
    EventEnumerationComplete := by
  intro n hn trace hrun
  have bounds : ∀ s ∈ (Finset.range n).erase 0, 0 < s ∧ s ≤ n - 1 := by
    intro s hs
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hs
    have hlt := Finset.mem_range.mp hm
    omega
  have h := Event.verifyRuns_sound (rev := []) bounds (checked n hn) hrun
  have hp := @of_decide_eq_true _ _ h
  simpa only [List.reverse_nil, List.nil_append] using hp

theorem event_enumeration_rejects (complete : EventEnumerationComplete) :
    AllEventRunsRejected := by
  intro n hn trace hrun
  exact List.all_eq_true.mp Event.all_layout_cases _ (complete n hn trace hrun)

theorem grid_rejections_of_event_rejections (reject : AllEventRunsRejected) :
    AllGridRejections := by
  intro n hn hgrid
  obtain ⟨tiles, hp⟩ := hgrid
  have hheight := listed_ge_width n hn
  have hneed : 0 < Lower.listedHeight n + 1 - n := by omega
  obtain ⟨trace, hrun, hreal⟩ := hp.exists_eventRun (by omega) hneed
  exact Event.rejectLayout_sound (reject n hn trace hrun) ⟨tiles, hp, hreal⟩

theorem all_source_maxima_of_grid_rejections (upper : AllGridRejections) :
    AllSourceMaxima := by
  intro n hn
  refine ⟨Lower.all_lower n hn, ?_⟩
  intro T hT
  by_contra hnot
  have hheight := listed_ge_width n hn
  have hneed : 0 < Lower.listedHeight n + 1 - n := by omega
  have heq : n + (Lower.listedHeight n + 1 - n) = Lower.listedHeight n + 1 := by omega
  have hab : Achievable n (n + (Lower.listedHeight n + 1 - n)) := by
    rw [heq]
    exact achievable_mono (by omega) hT
  exact upper n hn (Event.toGridPacking (by omega) hneed hab)

theorem all_source_maxima_of_event_rejections (reject : AllEventRunsRejected) :
    AllSourceMaxima :=
  all_source_maxima_of_grid_rejections (grid_rejections_of_event_rejections reject)

theorem all_source_maxima_of_complete_enumeration (complete : EventEnumerationComplete) :
    AllSourceMaxima :=
  all_source_maxima_of_event_rejections (event_enumeration_rejects complete)

theorem all_source_maxima_of_reference_checks (checked : AllReferenceChecks) :
    AllSourceMaxima :=
  all_source_maxima_of_complete_enumeration (event_enumeration_of_reference_checks checked)

#print axioms Lower.all_lower
#print axioms Event.toGridPacking
#print axioms all_source_maxima_of_grid_rejections
#print axioms all_source_maxima_of_event_rejections
#print axioms all_source_maxima_of_complete_enumeration
#print axioms all_source_maxima_of_reference_checks

end A350417
