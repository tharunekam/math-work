import W19FirstRunData
import Mathlib.Tactic.IntervalCases
namespace W19FirstRunInvariant
open W19FirstRunData

/-- State 4r+bits remembers the number of maximal owner runs and one
attainment bit per pending gap. Action 0..3 is low-owner gap 1..4,
4..7 is high-owner gap 1..4, 8 ignores a leaf of a third owner. -/
def pair (z a : Nat) : Option Nat := do
  if 8 ≤ a then return z
  let s := a/4
  let g := a%4+1
  let r := z/4
  let bits := z%4
  if r == 0 && s == 1 then failure
  let r' := if r == 0 || (r-1)%2 != s then r+1 else r
  if r' > 13 then failure
  let n := (r+1-s)/2-1
  if 0 < n && n < 6-s then
    let cap ← (if s == 0 then #[2,3,4,3,2] else #[1,1,1,1])[n-1]?
    if cap < g then failure
    let bit := 2^s
    let hit := if g == cap then bits ||| bit else bits
    if r < r' then
      if hit &&& bit == 0 then failure
      return 4*r'+(hit-bit)
    return 4*r'+hit
  return 4*r'+bits

def role (lo hi a : Nat) : Nat :=
  if a/4=lo then a%4 else if a/4=hi then 4+a%4 else 8

theorem role_lt (lo hi a : Nat) : role lo hi a < 9 := by unfold role; split <;> (try split) <;> omega

abbrev State := Nat × Nat × Nat
def advance (z : State) (a : Nat) : Option State := do
  let ab ← pair z.1 (role 0 1 a)
  let ac ← pair z.2.1 (role 0 2 a)
  let bc ← pair z.2.2 (role 1 2 a)
  return (ab,ac,bc)

def run (z : State) : List Nat → Option State
  | [] => some z
  | a::w => (advance z a).bind (fun t => run t w)

def mask (i : Nat) := masks[i]?.getD 0
def idAt (a b : Nat) := (row a)[b]?.getD 0
def imageAt (i role : Nat) := (image i)[role]?.getD 0
def covered (x y : Nat) := x &&& y == x

def icheck (i : Nat) : Bool := (List.range 9).all fun k => (List.range 56).all fun c =>
  !(mask i).testBit c || match pair c k with
    | none => true
    | some d => decide (d<56) && (imageAt i k).testBit d

def cellCheck (a b : Nat) : Bool :=
  let i := idAt a b
  i==0 || (decide (i<58) && (List.range 12).all fun e =>
    match pair a (role 0 1 e),pair b (role 0 2 e) with
    | some a',some b' =>
      decide (a'<56 ∧ b'<56) && covered (imageAt i (role 1 2 e)) (mask (idAt a' b'))
    | _,_ => true)

def rcheck (a : Nat) := (List.range 56).all (cellCheck a)

def Good (z : State) : Prop :=
  z.1<56 ∧ z.2.1<56 ∧ z.2.2<56 ∧ (mask (idAt z.1 z.2.1)).testBit z.2.2 = true
instance (z : State) : Decidable (Good z) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ = true))

theorem covered_mem {x y c : Nat} (h : covered x y = true) (hx : x.testBit c = true) :
    y.testBit c = true := by
  have eq : x &&& y = x := beq_iff_eq.mp h
  have e := congrArg (fun n : Nat => n.testBit c) eq
  simpa [Nat.testBit_and,hx] using e

theorem step_good (hi : ∀ i < 58, icheck i = true) (hr : ∀ a < 56, rcheck a=true)
    {z t : State} {e : Nat} (hz : Good z) (he : e<12) (hs : advance z e=some t) : Good t := by
  obtain ⟨a,b,c⟩ := z
  obtain ⟨ha,hb,hc,hit⟩ := hz
  have cell := List.all_eq_true.mp (hr a ha) b (List.mem_range.mpr hb)
  have notzero : idAt a b ≠ 0 := by
    intro h
    change (mask (idAt a b)).testBit c = true at hit
    rw [h] at hit
    have zero : mask 0=0 := by decide
    simp [zero] at hit
  have dc : (decide (idAt a b < 58) && (List.range 12).all (fun e =>
    match pair a (role 0 1 e), pair b (role 0 2 e) with
    | some a',some b' => decide (a'<56 ∧ b'<56) && covered (imageAt (idAt a b) (role 1 2 e)) (mask (idAt a' b'))
    | _, _ => true)) = true := by simpa [cellCheck,notzero] using cell
  have hc1 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp dc).2 e (List.mem_range.mpr he)
  have hc2 := List.all_eq_true.mp (List.all_eq_true.mp (hi _ (of_decide_eq_true (Bool.and_eq_true_iff.mp dc).1))
    (role 1 2 e) (List.mem_range.mpr (role_lt _ _ _))) c (List.mem_range.mpr hc)
  change (mask (idAt a b)).testBit c = true at hit
  simp only [hit,Bool.not_true,Bool.false_or] at hc2
  cases e1 : pair a (role 0 1 e) <;> cases e2 : pair b (role 0 2 e) <;> cases e3 : pair c (role 1 2 e) <;>
    simp [advance,e1,e2,e3] at hs
  subst t
  simp [e1,e2] at hc1
  simp [e3] at hc2
  exact ⟨hc1.1.1,hc1.1.2,hc2.1,covered_mem hc1.2 hc2.2⟩

theorem run_good (hi : ∀ i < 58, icheck i = true) (hr : ∀ a < 56, rcheck a=true)
    {z t : State} {w : List Nat} (hz : Good z) (hw : ∀ e ∈ w, e<12) (h : run z w = some t) : Good t := by
  induction w generalizing z with
  | nil => cases Option.some.inj h; exact hz
  | cons a w ih =>
    cases eq : advance z a with
    | none => simp [run,eq] at h
    | some u =>
      exact ih (step_good hi hr hz (hw a (.head _)) eq) (fun e he => hw e (.tail _ he)) (by simpa [run,eq] using h)

end W19FirstRunInvariant
