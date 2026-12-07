prelude
import Init.Omega
import PairTransfer
import CoreWindowCharging

namespace Rule30DecisionPotential
open Rule30SharpFlipTransfer (Orbit Law bit tick)
open Rule30WindowSum (total)

inductive Rank where
  | leaf (value : Nat)
  | branch (zero one : Rank)
deriving Inhabited

abbrev Stream := Nat → Bool
def tail (f : Stream) : Stream := fun i => f (i+1)

def Rank.read : Rank → Stream → Nat
  | .leaf v, _ => v
  | .branch zero one, x =>
    if x 0 then one.read (tail x) else zero.read (tail x)

def Rank.take : Rank → Bool → Rank
  | .leaf v, _ => .leaf v
  | .branch a b, bit => if bit then b else a

theorem read_take (r : Rank) (x : Stream) :
    r.read x = (r.take (x 0)).read (tail x) := by
  cases r with
  | leaf v => rfl
  | branch a b => cases h : x 0 <;> simp [Rank.read,Rank.take,h]

def emitted (l c : Bool) (x : Stream) : Stream
  | 0 => tick l c (x 0)
  | n+1 => emitted c (x 0) (tail x) n

def closed : Rank → Rank → Bool
  | .leaf _, .leaf _ => true
  | _,_ => false

def terminal : Rank → Rank → Nat → Nat → Bool
  | .leaf s, .leaf t, u, v => decide (u+t≤v+s)
  | _,_,_,_ => false

def check : Nat → Rank → Rank → Bool → Bool → Nat → Nat → Bool
  | 0, s, t, _, _, u, v => terminal s t u v
  | n+1, s, t, l, c, u, v =>
    if closed s t then terminal s t u v else
      check n (s.take false) (t.take (tick l c false)) c false u v &&
      check n (s.take true) (t.take (tick l c true)) c true u v

private theorem terminal_sound {s t : Rank} {u v : Nat} (x y : Stream)
    (h : terminal s t u v=true) : u+t.read y ≤ v+s.read x := by
  cases s <;> cases t <;> simp_all [Rank.read,terminal]

theorem check_sound (n : Nat) (s t : Rank) (l c : Bool) (u v : Nat) (x : Stream)
    (h : check n s t l c u v = true) :
    u+t.read (emitted l c x) ≤ v+s.read x := by
  induction n generalizing s t l c x with
  | zero => exact terminal_sound x (emitted l c x) h
  | succ n ih =>
    by_cases done : closed s t=true
    · exact terminal_sound x (emitted l c x) (by simpa [check,done] using h)
    · have both := h
      simp [check,done] at both
      rw [read_take t,read_take s]
      change u+(t.take (tick l c (x 0))).read (emitted c (x 0) (tail x)) ≤
        v+(s.take (x 0)).read (tail x)
      cases hx : x 0
      · apply ih
        exact both.1
      · apply ih
        exact both.2

def transform (b : Bool) (x : Stream) : Stream
  | 0 => tick b (x 0) (x 1)
  | i+1 => tick (x i) (x (i+1)) (x (i+2))

private theorem emitted_sites (x : Stream) (i : Nat) :
    emitted (x 0) (x 1) (tail (tail x)) i =
    tick (x i) (x (i+1)) (x (i+2)) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (tail x)

theorem local_budget (r : Rank) (cost price depth : Nat)
    (cert : ∀ b c d : Bool, check depth ((r.take c).take d) (r.take (tick b c d))
      c d (cost*bit d) (price*bit b) = true) (b : Bool) (x : Stream) :
    cost*bit (x 1)+r.read (transform b x) ≤ price*bit b+r.read x := by
  have h := check_sound depth _ _ _ _ _ _ (tail (tail x)) (cert b (x 0) (x 1))
  have em : emitted (x 0) (x 1) (tail (tail x)) = tail (transform b x) := by
    funext i
    exact emitted_sites x i
  rw [em] at h
  rw [read_take r (transform b x),read_take r x,read_take (r.take (x 0)) (tail x)]
  exact h

def cells (x : Orbit) (t : Nat) (z : Int) : Stream := fun j => x t (z+1+(j:Int))

private theorem next_row (x : Orbit) (law : Law x) (t : Nat) (z : Int) :
    cells x (t+1) z = transform (x t z) (cells x t z) := by
  have fw (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
  funext i
  cases i with
  | zero =>
    simp only [cells,transform,fw]
    congr 2 <;> omega
  | succ i =>
    simp only [cells,transform,fw]
    congr 2 <;> omega

def Rank.maxValue : Rank → Nat
  | .leaf v => v
  | .branch a b => max a.maxValue b.maxValue

theorem rank_bounded (r : Rank) (x : Stream) : r.read x ≤ r.maxValue := by
  induction r generalizing x with
  | leaf v => exact Nat.le_refl _
  | branch a b ia ib =>
    cases h : x 0
    · simpa [Rank.read,Rank.maxValue,h] using Nat.le_trans (ia (tail x)) (Nat.le_max_left _ b.maxValue)
    · simpa [Rank.read,Rank.maxValue,h] using Nat.le_trans (ib (tail x)) (Nat.le_max_right a.maxValue _)

theorem population (r : Rank) (cost price depth cap : Nat) (bound : r.maxValue ≤ cap)
    (cert : ∀ b c d : Bool, check depth ((r.take c).take d) (r.take (tick b c d))
      c d (cost*bit d) (price*bit b) = true)
    (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    cost*total (fun i=>bit (x (a+i) (z+2))) n ≤
      price*total (fun i=>bit (x (a+i) z)) n + cap := by
  let f (t : Nat) := r.read (cells x t z)
  have step (t : Nat) : cost*bit (x t (z+2))+f (t+1) ≤ price*bit (x t z)+f t := by
    have h := local_budget r cost price depth cert (x t z) (cells x t z)
    rw [←next_row x law t z] at h
    change cost*bit (x t (z+1+(1:Int)))+f (t+1) ≤ price*bit (x t z)+f t at h
    simpa only [show z+1+(1:Int)=z+2 by omega] using h
  have terms (i : Nat) :
      cost*total (fun j=>bit (x (a+j) (z+2))) i + f (a+i) ≤
      price*total (fun j=>bit (x (a+j) z)) i + f a := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      have e := step (a+i)
      simp only [total,Nat.mul_add,show a+(i+1)=a+i+1 by omega]
      omega
  have hn:=terms n
  have bound0 : f a≤cap := Nat.le_trans (rank_bounded r _) bound
  omega

end Rule30DecisionPotential
#print axioms Rule30DecisionPotential.check_sound
#print axioms Rule30DecisionPotential.local_budget
#print axioms Rule30DecisionPotential.population
