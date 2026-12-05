module

prelude
public import WeightedCoverCut
import Init.RCases

@[expose] public section

namespace A154258.CoverReplay

open WeightedCut

/-- A leaf supplies nonnegative integer weights, row capacities and a cutoff.
A split supplies a pivot row, its candidate labels, and child node addresses. -/
inductive Node where
  | cut (weight cap : Nat → Nat) (threshold : Nat)
  | split (pivot : Nat) (labels : List Nat) (child : Nat → Nat)

def classMass (xs : List Nat) (w : Nat → Nat) (label : Nat → Nat → Nat) (i c : Nat) :=
  mass xs (fun x => if label i x = c then w x else 0)

def fits (xs : List Nat) (w cap : Nat → Nat) (label : Nat → Nat → Nat) (i : Nat) : Bool :=
  xs.all fun x => decide (classMass xs w label i (label i x) ≤ cap i)

def removeClass (xs : List Nat) (label : Nat → Nat → Nat) (i c : Nat) :=
  xs.filter fun x => label i x != c

/-- Fuel handles arbitrary finite graphs of certificates, including cyclic input. -/
def check (nodes : Nat → Node) (label : Nat → Nat → Nat) (h : Nat) :
    Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, addr, xs, rows =>
    match nodes addr with
    | .cut w cap t =>
      rows.all (fits xs w cap label) &&
      decide (mass rows cap + (t*h + mass xs (fun x => w x-t)) < mass xs w)
    | .split i cs child =>
      !cs.isEmpty && xs.all (fun x => cs.contains (label i x)) &&
      cs.all (fun c => check nodes label h fuel (child c) (removeClass xs label i c)
        (rows.filter fun j => j != i))

theorem fits_sound (xs : List Nat) (w cap : Nat → Nat) (label : Nat → Nat → Nat) (i c : Nat)
    (ok : fits xs w cap label i = true) : classMass xs w label i c ≤ cap i := by
  rcases Classical.em (∃ x ∈ xs, label i x = c) with occurs | occurs
  · obtain ⟨x,hx,rfl⟩ := occurs
    exact of_decide_eq_true (List.all_eq_true.mp ok x hx)
  · have hz : classMass xs w label i c ≤ mass xs (fun _ => 0) := by
      apply mass_mono
      intro x hx
      have hne : label i x ≠ c := fun e => occurs ⟨x,hx,e⟩
      simp [hne]
    rw [mass_zero] at hz
    exact Nat.le_trans hz (Nat.zero_le _)

theorem mass_filter_le (xs : List Nat) (keep : Nat → Bool) (w : Nat → Nat) :
    mass (xs.filter keep) w ≤ mass xs w := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases e : keep x <;> simp [e,mass_cons]
    · omega
    · exact ih

/-- A positive replay is a certificate against arbitrary assignments of one label
per row, even if an arbitrary set of up to h point occurrences may be marked. -/
theorem check_sound (nodes : Nat → Node) (label : Nat → Nat → Nat) (h fuel addr : Nat)
    (xs rows : List Nat) (pick : Nat → Nat) (marked : Nat → Bool)
    (hc : mass xs (fun x => if marked x then 1 else 0) ≤ h)
    (ok : check nodes label h fuel addr xs rows = true) :
    ¬ ∀ x ∈ xs, marked x = true ∨ ∃ i ∈ rows, label i x = pick i := by
  induction fuel generalizing addr xs rows with
  | zero => simp [check] at ok
  | succ fuel ih =>
    intro covers
    cases shape : nodes addr with
    | cut w cap t =>
      simp only [check,shape,Bool.and_eq_true,decide_eq_true_eq] at ok
      have hr : ∀ i ∈ rows, mass xs (fun x => if decide (label i x = pick i) then w x else 0) ≤ cap i := by
        intro i hi
        simpa [classMass] using fits_sound xs w cap label i (pick i) (List.all_eq_true.mp ok.1 i hi)
      have cov : ∀ x ∈ xs, marked x = true ∨ ∃ i ∈ rows, decide (label i x = pick i) = true := by
        simpa only [decide_eq_true_eq] using covers
      exact Nat.not_le_of_gt ok.2 <| weighted_cover_bound xs rows w cap
        (fun i x => decide (label i x = pick i)) marked h t hr hc cov
    | split i cs child =>
      simp only [check,shape,Bool.and_eq_true,Bool.not_eq_true'] at ok
      obtain ⟨⟨nonempty,classes⟩,kids⟩ := ok
      have first : ∃ c, c ∈ cs := by
        cases cs with
        | nil => contradiction
        | cons c rest => exact ⟨c,by simp⟩
      obtain ⟨fallback,hfallback⟩ := first
      let c := if pick i ∈ cs then pick i else fallback
      have hmem : c ∈ cs := by
        rcases Classical.em (pick i ∈ cs) with present | present <;> simp [c,present,hfallback]
      have forced : ∀ x ∈ xs, label i x = pick i → label i x = c := by
        intro x hx e
        have present : label i x ∈ cs := by simpa using List.all_eq_true.mp classes x hx
        rw [e] at present
        simp [c,present,e]
      have hc' := Nat.le_trans (mass_filter_le xs (fun x => label i x != c)
        (fun x => if marked x then 1 else 0)) hc
      apply ih (child c) (removeClass xs label i c) (rows.filter fun j => j != i) hc'
        (List.all_eq_true.mp kids c hmem)
      intro x hx
      obtain ⟨hxs,hrem⟩ := List.mem_filter.mp hx
      rcases covers x hxs with mark | ⟨j,hj,hit⟩
      · exact Or.inl mark
      · have hji : j ≠ i := by
          intro e
          subst j
          have neq : label i x ≠ c := by simpa using hrem
          exact neq (forced x hxs hit)
        exact Or.inr ⟨j,List.mem_filter.mpr ⟨hj,by simpa using hji⟩,hit⟩

/-- The number of surviving point occurrences exceeds the replay's allowance. -/
theorem survivors_gt (nodes : Nat → Node) (label : Nat → Nat → Nat) (h fuel addr : Nat)
    (xs rows : List Nat) (pick : Nat → Nat)
    (ok : check nodes label h fuel addr xs rows = true) :
    h < (xs.filter (fun x => rows.all (fun i => label i x != pick i))).length := by
  let keep : Nat → Bool := fun x => rows.all fun i => label i x != pick i
  have count : ∀ ys : List Nat, mass ys (fun x => if keep x then 1 else 0) = (ys.filter keep).length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases e : keep y <;> simp [mass_cons,e,ih,Nat.add_comm]
  apply Classical.byContradiction
  intro no
  have limit : (xs.filter keep).length ≤ h := Nat.le_of_not_gt no
  have hc : mass xs (fun x => if keep x then 1 else 0) ≤ h := by
    rw [count]
    exact limit
  apply check_sound nodes label h fuel addr xs rows pick keep hc ok
  intro x _
  rcases Classical.em (∃ i ∈ rows, label i x = pick i) with yes | nohit
  · exact Or.inr yes
  · apply Or.inl
    apply List.all_eq_true.mpr
    intro i hi
    have ne : label i x ≠ pick i := fun e => nohit ⟨i,hi,e⟩
    simpa using ne

end A154258.CoverReplay

#print axioms A154258.CoverReplay.check_sound

#print axioms A154258.CoverReplay.survivors_gt
