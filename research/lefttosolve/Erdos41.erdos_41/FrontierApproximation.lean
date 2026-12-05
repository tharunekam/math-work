module
prelude
public import FrontierViability

@[expose] public section
namespace Erdos41.FrontierApproximation

/-- Check admissibility as a next coordinate for a nonempty reversed seed. -/
def admissible (d : Nat → Nat) (depth : Nat) (r : List Nat) (x : Nat) : Bool :=
  decide (x≤d (depth+1)) && r.all (fun a => decide (a<x)) &&
    !((FrontierBitset.blocked r).testBit x || (FrontierExactBitset.twiceMask r).testBit (2*x))

theorem admissible_iff (d : Nat → Nat) (depth : Nat) (r : List Nat) (x seed : Nat)
    (hseed : seed∈r) (valid : PrefixTransplant.B3 (fun a => a∈r)) :
    admissible d depth r x=true ↔ FrontierViability.Eligible d depth r x := by
  simp only [admissible,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨cap,above⟩,bits⟩
    exact ⟨above,cap,(FrontierInsertionIff.insert_iff r x seed hseed valid above).mpr bits⟩
  · rintro ⟨above,cap,good⟩
    exact ⟨⟨cap,above⟩,(FrontierInsertionIff.insert_iff r x seed hseed valid above).mp good⟩

/-- The empty seed admits every singleton below the deadline. -/
theorem admissible_all_iff (d : Nat → Nat) (depth : Nat) (r : List Nat) (x : Nat)
    (valid : PrefixTransplant.B3 (fun a => a∈r)) :
    admissible d depth r x=true ↔ FrontierViability.Eligible d depth r x := by
  cases r with
  | cons seed r => exact admissible_iff d depth (seed::r) x seed (by simp) valid
  | nil =>
    have test : admissible d depth [] x=decide (x≤d (depth+1)) := by
      simp [admissible,FrontierExactBitset.twiceMask,FrontierBitset.blocked,FrontierBitset.rightShiftUnion]
    have singleton : PrefixTransplant.B3 (fun a => a∈[x]) := by
      intro u v hu hv hl hm _
      have l : u=List.replicate 3 x := List.eq_replicate_iff.mpr ⟨hl,fun a ha => by simpa using hu a ha⟩
      have r : v=List.replicate 3 x := List.eq_replicate_iff.mpr ⟨hm,fun a ha => by simpa using hv a ha⟩
      rw [l,r]
    rw [test,decide_eq_true_eq]
    exact ⟨fun cap => ⟨by simp,cap,singleton⟩,fun h => h.2.1⟩

def accepts (d : Nat → Nat) (depth : Nat) (r : List Nat) (horizon x : Nat) : Bool :=
  admissible d depth r x && !(FrontierCandidates.empty d horizon (depth+1) (x::r))

def firstFrom (p : Nat → Bool) : Nat → Nat → Nat
  | 0, lo => lo
  | fuel+1, lo => if p lo then lo else firstFrom p fuel (lo+1)

/-- The least next coordinate that can still survive the finite horizon.
The return value is the cap plus one when no candidate survives. -/
def first (d : Nat → Nat) (depth : Nat) (r : List Nat) (horizon : Nat) : Nat :=
  firstFrom (accepts d depth r horizon) (d (depth+1)+1) 0

private theorem firstFrom_eq (p : Nat → Bool) (fuel lo v : Nat) (start : lo≤v) (stop : v<lo+fuel)
    (atV : p v=true) (before : ∀x,lo≤x → x<v → p x=false) : firstFrom p fuel lo=v := by
  induction fuel generalizing lo with
  | zero => omega
  | succ fuel ih =>
    by_cases eq : lo=v
    · simp [firstFrom,eq,atV]
    · have lt : lo<v := by omega
      simp only [firstFrom,before lo (Nat.le_refl _) lt,Bool.false_eq_true,↓reduceIte]
      apply ih (lo+1) (by omega) (by omega)
      exact fun x hx hlt => before x (by omega) hlt

/-- The computable, finite-horizon least next coordinate eventually stabilizes
to the actual least child with arbitrarily long continuations. -/
theorem stabilizes_all (d : Nat → Nat) (depth : Nat) (r : List Nat)
    (ordered : r.Pairwise (· > ·)) (valid : PrefixTransplant.B3 (fun a => a∈r))
    (viable : FrontierViability.Viable d depth r) :
    ∃H, ∀h, H≤h → first d depth r h=FrontierViability.least d depth r ordered valid viable := by
  let v := FrontierViability.least d depth r ordered valid viable
  have spec := FrontierViability.least_spec d depth r ordered valid viable
  have survive (h : Nat) : accepts d depth r h v=true := by
    have adm := (admissible_all_iff d depth r v valid).mpr spec.1
    have alive : FrontierCandidates.empty d h (depth+1) (v::r)=false := spec.2.1 h
    simp [accepts,adm,alive]
  have eliminated (x : Nat) (lt : x<v) : ∃H, ∀h, H≤h → accepts d depth r h x=false := by
    cases adm : admissible d depth r x with
    | false => exact ⟨0,fun _ _ => by simp [accepts,adm]⟩
    | true =>
      have good := (admissible_all_iff d depth r x valid).mp adm
      have notAlive : ¬∀k, FrontierCandidates.empty d k (depth+1) (x::r)=false :=
        fun alive => Nat.not_le_of_lt lt (spec.2.2 x good alive)
      obtain ⟨k,dead⟩ := Classical.not_forall.mp notAlive
      have kill : FrontierCandidates.empty d k (depth+1) (x::r)=true := by
        cases b : FrontierCandidates.empty d k (depth+1) (x::r) <;> simp_all
      refine ⟨k,fun h kh => ?_⟩
      simp [accepts,FrontierHorizon.monotone d kh _ _ kill]
  have finite (n : Nat) (limit : n≤v) :
      ∃H, ∀x, x<n → ∀h,H≤h → accepts d depth r h x=false := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨A,ha⟩ := ih (by omega)
      obtain ⟨B,hb⟩ := eliminated n (by omega)
      refine ⟨max A B,?_⟩
      intro x lt h horizon
      by_cases eq : x=n
      · exact eq ▸ hb h (Nat.le_trans (Nat.le_max_right _ _) horizon)
      · exact ha x (by omega) h (Nat.le_trans (Nat.le_max_left _ _) horizon)
  obtain ⟨H,dead⟩ := finite v (Nat.le_refl _)
  refine ⟨H,fun h large => ?_⟩
  have lim : v≤d (depth+1) := spec.1.2.1
  exact firstFrom_eq (accepts d depth r h) (d (depth+1)+1) 0 v (Nat.zero_le _)
    (by omega) (survive h) (fun x _ lt => dead x lt h large)

theorem stabilizes (d : Nat → Nat) (depth : Nat) (r : List Nat) (seed : Nat)
    (_hseed : seed∈r) (ordered : r.Pairwise (· > ·)) (valid : PrefixTransplant.B3 (fun a => a∈r))
    (viable : FrontierViability.Viable d depth r) :
    ∃H, ∀h,H≤h → first d depth r h=FrontierViability.least d depth r ordered valid viable :=
  stabilizes_all d depth r ordered valid viable

end Erdos41.FrontierApproximation
#print axioms Erdos41.FrontierApproximation.stabilizes
#print axioms Erdos41.FrontierApproximation.stabilizes_all
