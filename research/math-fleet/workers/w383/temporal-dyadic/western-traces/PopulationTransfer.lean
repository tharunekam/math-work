prelude
import Init.Omega
import PairTransfer
import CoreWindowCharging

namespace Rule30PopulationTransfer
open Rule30SharpFlipTransfer (Orbit Law bit tick)
open Rule30WindowSum (total)

def black (x : Orbit) (a : Nat) (z : Int) (n : Nat) :=
  total (fun i=>bit (x (a+i) z)) n

def white (x : Orbit) (a : Nat) (z : Int) (n : Nat) :=
  total (fun i=>bit (!(x (a+i) z))) n

def rises (x : Orbit) (a : Nat) (z : Int) (n : Nat) :=
  total (fun i=>bit (!(x (a+i) z) && x (a+i+1) z)) n

private theorem add (f g : Nat → Nat) (n : Nat) :
    total (fun i=>f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem scale (d : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i=>d*f i) n=d*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

private theorem telescope (cost budget pot : Nat → Nat) (cap a n : Nat)
    (step : ∀ t, cost t+pot t≤budget t+pot (t+1)) (bounded : ∀ t, pot t≤cap) :
    total (fun i=>cost (a+i)) n≤total (fun i=>budget (a+i)) n+cap := by
  have all (i : Nat) : total (fun j=>cost (a+j)) i+pot a ≤
      total (fun j=>budget (a+j)) i+pot (a+i) := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      have p:=step (a+i)
      simp only [total,show a+(i+1)=a+i+1 by omega]
      omega
  have q:=all n
  have p:=bounded (a+n)
  omega

private def pot_west_white (l b r : Bool) : Nat :=
  (if l then (if b then 1 else 2) else (if b then 0 else 1))

private theorem local_west_white : ∀ w l b r e : Bool,
    bit (!w)+pot_west_white l b r≤(2*bit (!b))+
      pot_west_white (tick w l b) (tick l b r) (tick b r e) := by decide

theorem west_white (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    white x a (z-2) n≤2*white x a z n+2 := by
  let p (t : Nat) := pot_west_white (x t (z-1)) (x t z) (x t (z+1))
  let c : Nat → Nat := fun t=>bit (!(x t (z-2)))
  let b : Nat → Nat := fun t=>2*bit (!(x t z))
  have step (t : Nat) : c t+p t≤b t+p (t+1) := by
    have fw (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
    unfold c b p
    simp only [fw,show z-1-1=z-2 by omega,show z-1+1=z by omega,
      show z+1-1=z by omega,show z+1+1=z+2 by omega]
    exact local_west_white _ _ _ _ _
  have cap : ∀ l b r : Bool,pot_west_white l b r≤2 := by decide
  have h:=telescope c b p 2 a n step (fun t=>cap _ _ _)
  dsimp only [b,c] at h
  simpa only [white,scale] using h

private def pot_west_black (l b r : Bool) : Nat :=
  (if l then (if b then (if r then 3 else 1) else 1) else (if b then 2 else (if r then 2 else 0)))

private theorem local_west_black : ∀ w l b r e : Bool,
    bit w+pot_west_black l b r≤(4*bit b)+
      pot_west_black (tick w l b) (tick l b r) (tick b r e) := by decide

theorem west_black (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    black x a (z-2) n≤4*black x a z n+3 := by
  let p (t : Nat) := pot_west_black (x t (z-1)) (x t z) (x t (z+1))
  let c : Nat → Nat := fun t=>bit (x t (z-2))
  let b : Nat → Nat := fun t=>4*bit (x t z)
  have step (t : Nat) : c t+p t≤b t+p (t+1) := by
    have fw (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
    unfold c b p
    simp only [fw,show z-1-1=z-2 by omega,show z-1+1=z by omega,
      show z+1-1=z by omega,show z+1+1=z+2 by omega]
    exact local_west_black _ _ _ _ _
  have cap : ∀ l b r : Bool,pot_west_black l b r≤3 := by decide
  have h:=telescope c b p 3 a n step (fun t=>cap _ _ _)
  dsimp only [b,c] at h
  simpa only [black,scale] using h

private def pot_excess_center_black_per_rise (l b r : Bool) : Nat :=
  (if l then (if b then 1 else 2) else (if b then 0 else 1))

private theorem local_excess_center_black_per_rise : ∀ w l b r e : Bool,
    bit b+pot_excess_center_black_per_rise l b r≤(bit w+1*bit (!b && tick l b r))+
      pot_excess_center_black_per_rise (tick w l b) (tick l b r) (tick b r e) := by decide

theorem excess_center_black_per_rise (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    black x a z n≤black x a (z-2) n+rises x a z n+2 := by
  let p (t : Nat) := pot_excess_center_black_per_rise (x t (z-1)) (x t z) (x t (z+1))
  let c : Nat → Nat := fun t=>bit (x t z)
  let b : Nat → Nat := fun t=>bit (x t (z-2))+1*bit (!(x t z) && x (t+1) z)
  have step (t : Nat) : c t+p t≤b t+p (t+1) := by
    have fw (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
    unfold c b p
    simp only [fw,show z-1-1=z-2 by omega,show z-1+1=z by omega,
      show z+1-1=z by omega,show z+1+1=z+2 by omega]
    exact local_excess_center_black_per_rise _ _ _ _ _
  have cap : ∀ l b r : Bool,pot_excess_center_black_per_rise l b r≤2 := by decide
  have h:=telescope c b p 2 a n step (fun t=>cap _ _ _)
  dsimp only [b,c] at h
  simpa only [black,rises,add,scale,Nat.one_mul] using h

private def pot_excess_west_black_per_rise (l b r : Bool) : Nat :=
  (if l then (if b then 0 else 1) else (if b then 0 else (if r then 2 else 0)))

private theorem local_excess_west_black_per_rise : ∀ w l b r e : Bool,
    bit w+pot_excess_west_black_per_rise l b r≤(bit b+3*bit (!b && tick l b r))+
      pot_excess_west_black_per_rise (tick w l b) (tick l b r) (tick b r e) := by decide

theorem excess_west_black_per_rise (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    black x a (z-2) n≤black x a z n+3*rises x a z n+2 := by
  let p (t : Nat) := pot_excess_west_black_per_rise (x t (z-1)) (x t z) (x t (z+1))
  let c : Nat → Nat := fun t=>bit (x t (z-2))
  let b : Nat → Nat := fun t=>bit (x t z)+3*bit (!(x t z) && x (t+1) z)
  have step (t : Nat) : c t+p t≤b t+p (t+1) := by
    have fw (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
    unfold c b p
    simp only [fw,show z-1-1=z-2 by omega,show z-1+1=z by omega,
      show z+1-1=z by omega,show z+1+1=z+2 by omega]
    exact local_excess_west_black_per_rise _ _ _ _ _
  have cap : ∀ l b r : Bool,pot_excess_west_black_per_rise l b r≤2 := by decide
  have h:=telescope c b p 2 a n step (fun t=>cap _ _ _)
  dsimp only [b,c] at h
  simpa only [black,rises,add,scale] using h

end Rule30PopulationTransfer
#print axioms Rule30PopulationTransfer.west_white
#print axioms Rule30PopulationTransfer.west_black
#print axioms Rule30PopulationTransfer.excess_center_black_per_rise
#print axioms Rule30PopulationTransfer.excess_west_black_per_rise
