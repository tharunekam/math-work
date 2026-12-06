import W51SponsorSparseSearch

/-! Compute the finite GE2 test from one packed boundary trace and
one final automaton state. A failed transition persists at later ticks. -/
namespace W51.SponsorSparseFast

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13
open Rule30ZeroBoundary.IntegerForm (F iter)

def packed : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,y => (y.testBit 0).toNat + 2*packed n (F y)

theorem packed_spec (n y j : Nat) (inside : j<n) : (packed n y).testBit j=tr y j := by
  induction n generalizing y j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      change ((y.testBit 0).toNat+2*packed n (F y)).testBit 0=y.testBit 0
      cases h : y.testBit 0 <;> simp <;> omega
    | succ i =>
      rw [packed,Nat.testBit_succ]
      have half : ((y.testBit 0).toNat+2*packed n (F y))/2=packed n (F y) := by
        cases y.testBit 0 <;> simp <;> omega
      rw [half,ih _ _ (by omega)]
      unfold tr
      rw [iter_succ_right]

private theorem run_prefix (k : Nat → Bool) (a b : Nat) (inside : a≤b)
    (live : (run 1 k 10 b).isSome=true) : (run 1 k 10 a).isSome=true := by
  induction b generalizing a with
  | zero => have e : a=0 := by omega
            simpa only [e] using live
  | succ b ih =>
    by_cases top : a=b+1
    · simpa only [top] using live
    · apply ih a (by omega)
      cases h : run 1 k 10 b with
      | none => simp [run_succ,h] at live
      | some q => rfl

def logic (b : Nat → Bool) (m : Nat) :=
  !b 0 && (List.range m).all (fun j => b (2*j+1)) &&
  (List.range (m-1)).all (fun j => b (2*j) || b (2*j+2)) &&
  (run 1 (fun s => s%2==0 && !b s) 10 (2*m-1)).isSome

theorem logic_spec (b : Nat → Bool) (m : Nat) (pos : 0<m) : logic b m=true ↔ GE2 b m := by
  unfold logic
  simp only [Bool.and_eq_true_iff,List.all_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨start,odd⟩,pair⟩,last⟩
    exact ⟨⟨fun _ => start,fun j h => odd j (List.mem_range.mpr h),
      fun j h => pair j (List.mem_range.mpr (by omega))⟩,
      fun j h => run_prefix _ j (2*m-1) (by omega) last⟩
  · rintro ⟨⟨start,odd,pair⟩,runOK⟩
    refine ⟨⟨⟨start pos,fun j h => odd j (List.mem_range.mp h)⟩,?_⟩,runOK _ (by omega)⟩
    intro j h
    have := List.mem_range.mp h
    exact pair j (by omega)

def check (m y : Nat) := logic (fun j => (packed (2*m) y).testBit j) m

theorem check_spec (m y : Nat) (pos : 0<m) : check m y=true ↔ GE2 (tr y) m := by
  rw [check,logic_spec _ _ pos]
  exact ⟨prefixDet_GE2 _ _ m (packed_spec (2*m) y),prefixDet_GE2 _ _ m (fun j h => (packed_spec _ _ _ h).symm)⟩

def frontier (M : Nat) : Nat → List Nat
  | 0 => [0]
  | m+1 => ((frontier M m).flatMap (W51.SponsorSparseSearch.extend m)).filter (fun y =>
      check (m+1) y && decide (wtH (2*(m+1)) y≤M))

theorem frontier_eq (M m : Nat) : frontier M m=W51.SponsorSparseSearch.frontier M m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [frontier,W51.SponsorSparseSearch.frontier,ih]
    congr 1
    funext y
    have eq : check (m+1) y=ge2B (m+1) y := by
      apply Bool.eq_iff_iff.mpr
      exact (check_spec (m+1) y (by omega)).trans (W51.SponsorSparseSearch.boolean_iff (m+1) y (by omega)).symm
    rw [eq]

#print axioms packed_spec
#print axioms logic_spec
#print axioms check_spec
#print axioms frontier_eq
end W51.SponsorSparseFast
