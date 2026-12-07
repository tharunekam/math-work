prelude
import Init.Omega
import PairTransfer
import CoreWindowCharging

namespace Rule30EasternBoundary
open Rule30SharpFlipTransfer (Orbit Law bit tick)
open Rule30WindowSum (total)

private def height (a1 a2 a3 a4 a5 : Bool) : Nat :=
  (if a1 then (if a2 then (if a3 then (if a4 then 3 else (if a5 then 3 else 7)) else (if a4 then 7 else (if a5 then 9 else 5))) else (if a3 then (if a4 then 5 else (if a5 then 5 else 9)) else 1)) else (if a2 then 0 else (if a3 then (if a4 then 8 else 4) else (if a4 then 6 else 2))))

private theorem bounded : ∀ a1 a2 a3 a4 a5 : Bool, height a1 a2 a3 a4 a5 ≤ 9 := by decide

private theorem height_zero : ∀ a1 a2 a3 a4 a5 : Bool,
    height a1 a2 a3 a4 a5 = 0 ↔ a1 = false ∧ a2 = true := by decide

private theorem descend : ∀ a1 a2 a3 a4 a5 r : Bool,
    height (tick true a1 a2) (tick a1 a2 a3) (tick a2 a3 a4) (tick a3 a4 a5) (tick a4 a5 r) ≤ height a1 a2 a3 a4 a5 - 1 := by decide

/-- Nine consecutive black boundary values settle the next pair for the following row. -/
theorem black_boundary_nine (x : Orbit) (law : Law x) (a : Nat) (z : Int)
    (held : ∀ i < 9, x (a+i) z = true) :
    x (a+9) (z+1) = false ∧ x (a+9) (z+2) = true := by
  let p (t : Nat) := height (x t (z+1)) (x t (z+2)) (x t (z+3)) (x t (z+4)) (x t (z+5))
  have step (t : Nat) (black : x t z = true) : p (t+1) ≤ p t - 1 := by
    dsimp only [p]
    simp only [law, show z+1-1=z by omega, show z+1+1=z+2 by omega,
      show z+2-1=z+1 by omega, show z+2+1=z+3 by omega,
      show z+3-1=z+2 by omega, show z+3+1=z+4 by omega,
      show z+4-1=z+3 by omega, show z+4+1=z+5 by omega,
      show z+5-1=z+4 by omega, show z+5+1=z+6 by omega, black]
    exact descend _ _ _ _ _ _
  have estimate (i : Nat) (hi : i ≤ 9) : p (a+i) ≤ 9-i := by
    induction i with
    | zero => exact bounded _ _ _ _ _
    | succ i ih =>
      have h := ih (by omega)
      have hs := step (a+i) (held i (by omega))
      change p (a+i+1) ≤ 9-(i+1)
      omega
  apply (height_zero _ _ _ _ _).mp
  have h := estimate 9 (by decide)
  change p (a+9)=0
  omega

private theorem budget (u v p : Nat → Nat) (d cap a n : Nat)
    (step : ∀ t, u t + p (t+1) ≤ d*v t + p t) (boundedP : ∀ t, p t ≤ cap) :
    total (fun i=>u (a+i)) n ≤ d * total (fun i=>v (a+i)) n + cap := by
  have h (i : Nat) : total (fun j=>u (a+j)) i+p (a+i) ≤
      d * total (fun j=>v (a+j)) i + p a := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      have hs := step (a+i)
      simp only [total,Nat.mul_add,show a+(i+1)=a+i+1 by omega]
      omega
  have hn := h n
  have hp := boundedP a
  omega

private def whitePotential (a1 a2 a3 a4 a5 : Bool) : Nat :=
  (if a1 then (if a2 then (if a3 then (if a4 then 2 else (if a5 then 2 else 5)) else (if a4 then 5 else (if a5 then 6 else 3))) else (if a3 then (if a4 then 4 else (if a5 then 4 else 7)) else 1)) else (if a2 then 0 else (if a3 then (if a4 then 6 else 3) else (if a4 then 5 else 2))))

private theorem white_cap : ∀ a1 a2 a3 a4 a5 : Bool, whitePotential a1 a2 a3 a4 a5 ≤ 7 := by decide

private theorem white_step : ∀ b a1 a2 a3 a4 a5 r : Bool,
    bit (!a2) + whitePotential (tick b a1 a2) (tick a1 a2 a3) (tick a2 a3 a4) (tick a3 a4 a5) (tick a4 a5 r) ≤ 6*bit (!b) + whitePotential a1 a2 a3 a4 a5 := by decide

theorem east_white (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    total (fun i=>bit (!(x (a+i) (z+2)))) n ≤
      6*total (fun i=>bit (!(x (a+i) z))) n+7 := by
  let p (t : Nat) := whitePotential (x t (z+1)) (x t (z+2)) (x t (z+3)) (x t (z+4)) (x t (z+5))
  let u (t : Nat) := bit (!(x t (z+2)))
  let v (t : Nat) := bit (!(x t z))
  have step (t : Nat) : u t+p (t+1) ≤ 6*v t+p t := by
    dsimp only [p,u,v]
    simp only [law, show z+1-1=z by omega, show z+1+1=z+2 by omega,
      show z+2-1=z+1 by omega, show z+2+1=z+3 by omega,
      show z+3-1=z+2 by omega, show z+3+1=z+4 by omega,
      show z+4-1=z+3 by omega, show z+4+1=z+5 by omega,
      show z+5-1=z+4 by omega, show z+5+1=z+6 by omega]
    exact white_step _ _ _ _ _ _ _
  exact budget u v p 6 7 a n step (fun t=>white_cap _ _ _ _ _)

private def blackPotential (a1 a2 a3 a4 a5 a6 : Bool) : Nat :=
  (if a1 then (if a2 then (if a3 then (if a4 then (if a5 then 2 else (if a6 then 2 else 4)) else (if a5 then 4 else (if a6 then 5 else 3))) else (if a4 then (if a5 then 3 else (if a6 then 3 else 5)) else 1)) else (if a3 then 0 else (if a4 then (if a5 then 4 else 2) else (if a5 then 3 else 1)))) else (if a2 then (if a3 then (if a4 then 2 else (if a5 then 2 else (if a6 then 4 else 6))) else (if a4 then (if a5 then 6 else 4) else (if a5 then 3 else (if a6 then 5 else 6)))) else (if a3 then (if a4 then (if a5 then 6 else (if a6 then 4 else 2)) else 2) else (if a4 then (if a5 then (if a6 then 2 else 4) else (if a6 then 4 else 6)) else 4))))

private theorem black_cap : ∀ a1 a2 a3 a4 a5 a6 : Bool, blackPotential a1 a2 a3 a4 a5 a6 ≤ 6 := by decide

private theorem black_step : ∀ b a1 a2 a3 a4 a5 a6 r : Bool,
    bit (a2) + blackPotential (tick b a1 a2) (tick a1 a2 a3) (tick a2 a3 a4) (tick a3 a4 a5) (tick a4 a5 a6) (tick a5 a6 r) ≤ 6*bit (b) + blackPotential a1 a2 a3 a4 a5 a6 := by decide

theorem east_black (x : Orbit) (law : Law x) (a n : Nat) (z : Int) :
    total (fun i=>bit ((x (a+i) (z+2)))) n ≤
      6*total (fun i=>bit ((x (a+i) z))) n+6 := by
  let p (t : Nat) := blackPotential (x t (z+1)) (x t (z+2)) (x t (z+3)) (x t (z+4)) (x t (z+5)) (x t (z+6))
  let u (t : Nat) := bit ((x t (z+2)))
  let v (t : Nat) := bit ((x t z))
  have step (t : Nat) : u t+p (t+1) ≤ 6*v t+p t := by
    dsimp only [p,u,v]
    simp only [law, show z+1-1=z by omega, show z+1+1=z+2 by omega,
      show z+2-1=z+1 by omega, show z+2+1=z+3 by omega,
      show z+3-1=z+2 by omega, show z+3+1=z+4 by omega,
      show z+4-1=z+3 by omega, show z+4+1=z+5 by omega,
      show z+5-1=z+4 by omega, show z+5+1=z+6 by omega,
      show z+6-1=z+5 by omega, show z+6+1=z+7 by omega]
    exact black_step _ _ _ _ _ _ _ _
  exact budget u v p 6 6 a n step (fun t=>black_cap _ _ _ _ _ _)

end Rule30EasternBoundary
#print axioms Rule30EasternBoundary.black_boundary_nine
#print axioms Rule30EasternBoundary.east_white
#print axioms Rule30EasternBoundary.east_black
