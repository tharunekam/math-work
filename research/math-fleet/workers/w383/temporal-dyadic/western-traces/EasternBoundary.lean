prelude
import Init.Omega
import PairTransfer

namespace Rule30EasternBoundary
open Rule30SharpFlipTransfer (Orbit Law tick)

private def height (a1 a2 a3 a4 a5 : Bool) : Nat :=
  (if a1 then (if a2 then (if a3 then (if a4 then 3 else (if a5 then 3 else 7)) else (if a4 then 7 else (if a5 then 9 else 5))) else (if a3 then (if a4 then 5 else (if a5 then 5 else 9)) else 1)) else (if a2 then 0 else (if a3 then (if a4 then 8 else 4) else (if a4 then 6 else 2))))

private theorem bounded : ∀ a1 a2 a3 a4 a5 : Bool, height a1 a2 a3 a4 a5 ≤ 9 := by decide

private theorem height_zero : ∀ a1 a2 a3 a4 a5 : Bool,
    height a1 a2 a3 a4 a5 = 0 ↔ a1 = false ∧ a2 = true := by decide

private theorem descend : ∀ a1 a2 a3 a4 a5 r : Bool,
    height (tick true a1 a2) (tick a1 a2 a3) (tick a2 a3 a4) (tick a3 a4 a5) (tick a4 a5 r) ≤ height a1 a2 a3 a4 a5 - 1 := by decide

/-- Nine consecutive black boundary values settle the next pair for the following row. -/
theorem black_boundary_nine (x : Orbit) (law : Law x) (a : Nat) (z : Int)
    (held : ∀ i, i < 9 → x (a+i) z = true) :
    x (a+9) (z+1) = false ∧ x (a+9) (z+2) = true := by
  let p (t : Nat) := height (x t (z+1)) (x t (z+2)) (x t (z+3)) (x t (z+4)) (x t (z+5))
  have step (t : Nat) (black : x t z = true) : p (t+1) ≤ p t - 1 := by
    have fw (i : Int) : x (t+1) i=tick (x t (i-1)) (x t i) (x t (i+1)) := law t i
    dsimp only [p]
    simp only [fw, show z+1-1=z by omega, show z+1+1=z+2 by omega,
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

private def site (z : Int) (j : Nat) := z + Int.ofNat (2*j)

private theorem site_succ (z : Int) (j : Nat) :
    site z (j+1) = site z j + 2 := by
  unfold site
  rw [Nat.mul_succ]
  exact (Int.add_assoc z (Int.ofNat (2*j)) 2).symm

/-- A continuously black site forces a growing checkerboard to its east. -/
theorem even_black (x : Orbit) (law : Law x) (a j t : Nat) (z : Int)
    (ht : 9*j ≤ t) (held : ∀ i, i ≤ t → x (a+i) z = true) :
    x (a+t) (z + Int.ofNat (2*j)) = true := by
  change x (a+t) (site z j) = true
  induction j generalizing t with
  | zero => simpa [site] using held t (Nat.le_refl t)
  | succ j ih =>
    let start := t-9
    have eq : a+start+9=a+t := by dsimp [start]; omega
    have history (i : Nat) (early : i<9) : x (a+start+i) (site z j)=true := by
      rw [Nat.add_assoc]
      apply ih (t:=start+i)
      · dsimp [start]; omega
      · intro u hu
        apply held
        dsimp [start] at hu
        omega
    have pair := black_boundary_nine x law (a+start) (site z j) history
    rw [eq] at pair
    rw [site_succ]
    exact pair.2

/-- Both members of every pair have settled by the stated time. -/
theorem eastern_checker (x : Orbit) (law : Law x) (a j t : Nat) (z : Int)
    (ht : 9*(j+1) ≤ t) (held : ∀ i, i ≤ t → x (a+i) z = true) :
    x (a+t) (z + Int.ofNat (2*j) + 1) = false ∧
    x (a+t) (z + Int.ofNat (2*j) + 2) = true := by
  let start := t-9
  have eq : a+start+9=a+t := by dsimp [start]; omega
  have history (i : Nat) (early : i<9) :
      x (a+start+i) (z + Int.ofNat (2*j)) = true := by
    rw [Nat.add_assoc]
    apply even_black x law a j (start+i) z
    · dsimp [start]; omega
    · intro u hu
      apply held
      dsimp [start] at hu
      omega
  have pair := black_boundary_nine x law (a+start) (z + Int.ofNat (2*j)) history
  rwa [eq] at pair

end Rule30EasternBoundary
#print axioms Rule30EasternBoundary.black_boundary_nine
#print axioms Rule30EasternBoundary.even_black
#print axioms Rule30EasternBoundary.eastern_checker
