import Mathlib.Data.List.Basic

/-! Checked finite invariants for simultaneous pair projections. A certificate
contains states and successor addresses, and is never trusted before checking.
No assumptions about unavoidability in an ordinal copy occur here. -/
namespace W19PatternAutomaton

abbrev Row := Nat × Array Nat
abbrev Transition := Nat → Nat → Option Nat

def edgeOK (step : Transition) (rows : Array Row) (r : Row) (a : Nat) : Bool :=
  match step r.1 a with
  | none => true
  | some s =>
    let k := r.2[a]?.getD rows.size
    if h : k < rows.size then decide (rows[k].1 = s) else false

def rowOK (q bad : Nat) (step : Transition) (rows : Array Row) (r : Row) : Bool :=
  decide (r.1 ≠ bad) && (List.range q).all (edgeOK step rows r)

def Valid (q bad : Nat) (step : Transition) (rows : Array Row) : Bool :=
  rows.toList.all (rowOK q bad step rows)

def Invariant (rows : Array Row) (s : Nat) : Prop := ∃ r ∈ rows, r.1 = s

theorem invariant_step {q bad : Nat} {step : Transition} {rows : Array Row}
    (hv : Valid q bad step rows = true) {s t a : Nat} (hs : Invariant rows s)
    (ha : a < q) (ht : step s a = some t) : Invariant rows t := by
  obtain ⟨r, hr, rfl⟩ := hs
  have hrow := List.all_eq_true.mp hv r (Array.mem_toList_iff.mpr hr)
  have hall := (Bool.and_eq_true_iff.mp hrow).2
  have he := List.all_eq_true.mp hall a (List.mem_range.mpr ha)
  unfold edgeOK at he
  rw [ht] at he
  dsimp only at he
  split at he
  next hk => exact ⟨_, Array.getElem_mem hk, of_decide_eq_true he⟩
  next => contradiction

theorem invariant_excludes {q bad : Nat} {step : Transition} {rows : Array Row}
    (hv : Valid q bad step rows = true) : ¬ Invariant rows bad := by
  rintro ⟨r, hr, he⟩
  have hrow := List.all_eq_true.mp hv r (Array.mem_toList_iff.mpr hr)
  exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hrow).1) he

def drive (step : Transition) (start : Nat) : List Nat → Option Nat
  | [] => some start
  | a :: w => (step start a).bind (fun s => drive step s w)

theorem drive_safe {q bad : Nat} {step : Transition} {rows : Array Row}
    (hv : Valid q bad step rows = true) {s : Nat} (hs : Invariant rows s)
    (w : List Nat) (hw : ∀ a ∈ w, a < q) : drive step s w ≠ some bad := by
  induction w generalizing s with
  | nil =>
    intro h
    have : s = bad := Option.some.inj h
    exact invariant_excludes hv (this ▸ hs)
  | cons a w ih =>
    rcases hh : step s a with _ | t
    · simp [drive, hh]
    · simpa only [drive, hh, Option.bind_some] using
        ih (invariant_step hv hs (hw a (.head _)) hh)
          (fun p hp => hw p (.tail _ hp))

/-- Each pair reads only its own two owners. Code zero is an empty projection;
1+2r+g records the current run r and whether its prescribed maximum has been
attained. A point higher than its run bound is forbidden immediately. -/
def pairStep (p : Array Nat) (lo hi code owner height : Nat) : Option Nat := do
  if owner ≠ lo && owner ≠ hi then return code
  let side := if owner = lo then 0 else 1
  let old := (code-1)/2
  let held := code ≠ 0 && side == old%2
  if code == 0 && side != 0 then failure
  if code != 0 && !held && (code-1)%2 == 0 then failure
  let r := if code == 0 then 0 else if held then old else old+1
  let cap ← p[r]?
  if height > cap then failure
  let good := (held && (code-1)%2 == 1) || height == cap
  return 1 + 2*r + (if good then 1 else 0)

def projectionStep (p : Array Nat) (levels : Nat) : Transition := fun s a => do
  let base := 2*p.size+1
  let o := a/levels
  let h := a%levels+1
  let ab ← pairStep p 0 1 (s/(base*base)) o h
  let ac ← pairStep p 0 2 ((s/base)%base) o h
  let bc ← pairStep p 1 2 (s%base) o h
  return (ab*base+ac)*base+bc

end W19PatternAutomaton
