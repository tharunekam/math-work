prelude
import Init.Omega
import CoreWindowCharging
import EasternPulseMachine

namespace Rule30GapBudget
open Rule30WindowSum (total)
open Rule30SharpFlipTransfer (Orbit Law bit)
open Rule30PulseMachine (State along along_succ along_second advance)

def nextAge (last h : Nat) (b : Bool) : Nat :=
  if b then 0 else min (h+1) last

def short (last h : Nat) (b : Bool) : Nat :=
  if b then (if h < last then 1 else 0) else 0

def clock (last : Nat) (b : Nat → Bool) : Nat → Nat
  | 0 => last
  | t+1 => nextAge last (clock last b t) (b t)

theorem clock_le (last : Nat) (b : Nat → Bool) (t : Nat) : clock last b t ≤ last := by
  cases t with
  | zero => exact Nat.le_refl _
  | succ t =>
    simp only [clock,nextAge]
    split
    · exact Nat.zero_le _
    · exact Nat.min_le_right _ _

def shortPairs (last : Nat) (b : Nat → Bool) (n : Nat) : Nat :=
  total (fun i => short last (clock last b i) (b i)) n

def value (mask : Nat) (s : State) : Nat := (mask >>> (4*s.val)) % 16

def Budget (above : Bool) (last price : Nat) (V : Nat → State → Nat) (h : Nat) : Prop :=
  ∀ (s : State) (b e : Bool),
    let east := bit (s.val.testBit 1)
    let twice := 2*bit b
    let h' := nextAge last h b
    (if above then east else twice) + V h' (advance s b e) ≤
      (if above then twice else east) + price * short last h b + V h s

theorem transfer (above : Bool) (last price cap : Nat) (V : Nat → State → Nat)
    (initial : ∀ s, V last s ≤ cap)
    (admissible : ∀ h, h ≤ last → Budget above last price V h)
    (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    let b := fun i => x (a+i) z
    let east := fun i => bit (x (a+i) (z+2))
    let twice := fun i => 2*bit (b i)
    total (if above then east else twice) n ≤
      total (if above then twice else east) n + price * shortPairs last b n + cap := by
  dsimp only
  let b := fun i => x (a+i) z
  let f := fun i => V (clock last b i) (along x (a+i) z)
  let east := fun i => bit (x (a+i) (z+2))
  let twice := fun i => 2*bit (b i)
  let lhs := if above then east else twice
  let rhs := if above then twice else east
  have step (i : Nat) : lhs i + f (i+1) ≤ rhs i + price*short last (clock last b i) (b i) + f i := by
    have h := admissible (clock last b i) (clock_le last b i) (along x (a+i) z)
      (b i) (x (a+i) (z+10))
    dsimp only at h
    rw [← along_succ x law (a+i) z, along_second] at h
    cases above <;> simpa [lhs,rhs,east,twice,f,clock,show a+(i+1)=a+i+1 by omega] using h
  have cum (i : Nat) : total lhs i + f i ≤ total rhs i + price*shortPairs last b i + f 0 := by
    induction i with
    | zero => simp [total,shortPairs]
    | succ i ih =>
      have next := step i
      simp only [total,shortPairs,Nat.mul_add] at ih ⊢
      omega
  have start : f 0 ≤ cap := initial _
  have bounded := cum n
  change total lhs n ≤ total rhs n + price*shortPairs last b n + cap
  omega

theorem total_twice (b : Nat → Bool) (n : Nat) :
    total (fun i=>2*bit (b i)) n=2*total (fun i=>bit (b i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih,Nat.mul_add]

end Rule30GapBudget
#print axioms Rule30GapBudget.transfer
#print axioms Rule30GapBudget.clock_le
#print axioms Rule30GapBudget.total_twice
