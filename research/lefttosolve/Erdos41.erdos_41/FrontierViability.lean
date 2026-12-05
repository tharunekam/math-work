module
prelude
public import FrontierDecision
public import FrontierHorizon

@[expose] public section
namespace Erdos41.FrontierViability

/-- Every finite search horizon has a continuation from the current row. -/
def Viable (d : Nat → Nat) (depth : Nat) (r : List Nat) : Prop :=
  ∀k, FrontierCandidates.empty d k depth r=false

def Eligible (d : Nat → Nat) (depth : Nat) (r : List Nat) (x : Nat) : Prop :=
  (∀a∈r,a<x) ∧ x≤d (depth+1) ∧ PrefixTransplant.B3 (fun a => a∈x::r)

/-- A row surviving every finite horizon has an admissible next element
which independently survives every finite horizon. An admissible viable
child also forces viability of its parent. -/
theorem children (d : Nat → Nat) (depth : Nat) (r : List Nat)
    (ordered : r.Pairwise (· > ·)) (old : PrefixTransplant.B3 (fun a => a∈r)) :
    Viable d depth r ↔ ∃x, Eligible d depth r x ∧ Viable d (depth+1) (x::r) := by
  constructor
  · intro alive
    apply Classical.byContradiction
    intro noChild
    have named (x : Nat) : ∃k, Eligible d depth r x →
        FrontierCandidates.empty d k (depth+1) (x::r)=true := by
      by_cases good : Eligible d depth r x
      · have neg : ¬∀k, FrontierCandidates.empty d k (depth+1) (x::r)=false :=
          fun h => noChild ⟨x,good,h⟩
        obtain ⟨k,hit⟩ := Classical.not_forall.mp neg
        refine ⟨k,fun _ => ?_⟩
        cases bit : FrontierCandidates.empty d k (depth+1) (x::r) <;> simp_all
      · exact ⟨0,fun h => False.elim (good h)⟩
    have uniform (ys : List Nat) : ∃k, ∀x∈ys, Eligible d depth r x →
        FrontierCandidates.empty d k (depth+1) (x::r)=true := by
      induction ys with
      | nil => exact ⟨0,by simp⟩
      | cons y ys ih =>
        obtain ⟨a,ha⟩ := named y
        obtain ⟨b,hb⟩ := ih
        refine ⟨max a b,?_⟩
        intro x hx elig
        rcases List.mem_cons.mp hx with rfl|hx
        · exact FrontierHorizon.monotone d (Nat.le_max_left _ _) _ _ (ha elig)
        · exact FrontierHorizon.monotone d (Nat.le_max_right _ _) _ _ (hb x hx elig)
    obtain ⟨k,stop⟩ := uniform (List.range (d (depth+1)+1))
    obtain ⟨xs,hl,hf,valid⟩ := FrontierDecision.of_false d (k+1) depth r ordered old (alive (k+1))
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨above,cap,fits⟩ := hf
      have hb : PrefixTransplant.B3 (fun a => a∈xs.reverse++x::r) := by
        simpa only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using valid
      have sub (a : Nat) (ha : a∈x::r) : a∈xs.reverse++x::r := List.mem_append_right _ ha
      have nextB : PrefixTransplant.B3 (fun a => a∈x::r) := by
        intro u v hu hv
        exact hb u v (fun a ha => sub a (hu a ha)) (fun a ha => sub a (hv a ha))
      have dead := stop x (List.mem_range.mpr (by omega)) ⟨above,cap,nextB⟩
      exact FrontierCandidates.refutes hb d k (depth+1) (x::r) xs dead sub
        (fun a ha => List.mem_append_left _ (by simpa using ha)) (by simpa using hl) fits
  · rintro ⟨x,⟨above,cap,nextB⟩,alive⟩
    have fresh : x∉r := fun h => Nat.lt_irrefl _ (above x h)
    have oldP : PrefixTransplant.Supported (fun a => a∈x::r) r :=
      fun a ha => List.mem_cons_of_mem _ ha
    have one : (FrontierBitset.blocked r).testBit x=false := by
      cases b : (FrontierBitset.blocked r).testBit x with
      | false => rfl
      | true => exact False.elim (FrontierBitset.blocked_excludes nextB r oldP x fresh b (by simp))
    have two : (FrontierExactBitset.twiceMask r).testBit (2*x)=false := by
      cases b : (FrontierExactBitset.twiceMask r).testBit (2*x) with
      | false => rfl
      | true => exact False.elim (FrontierExactBitset.twice_excludes nextB r oldP x fresh b (by simp))
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      cases bit : FrontierCandidates.empty d (k+1) depth r with
      | false => rfl
      | true =>
        have bad := FrontierHorizon.child d k depth r x above cap one two bit
        simp [alive k] at bad

theorem minimum {P : Nat → Prop} (some : ∃x,P x) : ∃x,P x ∧ ∀y,P y → x≤y := by
  obtain ⟨x,hx⟩ := some
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : ∃y,y<x ∧ P y
    · obtain ⟨y,lt,py⟩ := small
      exact ih y lt py
    · refine ⟨x,hx,fun y py => ?_⟩
      by_cases le : x≤y
      · exact le
      · exact False.elim (small ⟨y,by omega,py⟩)

/-- If the row is viable, there is a least admissible next value preserving
viability. This defines a deterministic choice even without a growth bound
on the first refuting search horizon. -/
noncomputable def least (d : Nat → Nat) (depth : Nat) (r : List Nat)
    (ordered : r.Pairwise (· > ·)) (old : PrefixTransplant.B3 (fun a => a∈r))
    (alive : Viable d depth r) : Nat := by
  classical
  exact Classical.choose (minimum ((children d depth r ordered old).mp alive))

theorem least_spec (d : Nat → Nat) (depth : Nat) (r : List Nat)
    (ordered : r.Pairwise (· > ·)) (old : PrefixTransplant.B3 (fun a => a∈r))
    (alive : Viable d depth r) :
    let x := least d depth r ordered old alive
    Eligible d depth r x ∧ Viable d (depth+1) (x::r) ∧
      ∀y, Eligible d depth r y → Viable d (depth+1) (y::r) → x≤y := by
  classical
  let h := (children d depth r ordered old).mp alive
  have p := Classical.choose_spec (minimum h)
  exact ⟨p.1.1,p.1.2,fun y hy hv => p.2 y ⟨hy,hv⟩⟩

end Erdos41.FrontierViability
#print axioms Erdos41.FrontierViability.children
#print axioms Erdos41.FrontierViability.least_spec
