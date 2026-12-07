prelude
import BlackPacking

namespace Rule30BlackSingleton
open Rule30BlackWitness (Orbit Law)
open Rule30BlackPacking (Site Box radius black_square)

def Seed (x : Orbit) := ∀z : Int,x 0 z=decide (z=0)

private theorem exterior (x : Orbit) (seed : Seed x) (law : Law x) (t : Nat) (z : Int)
    (out : z < -(t:Int) ∨ (t:Int)<z) : x t z=false := by
  induction t generalizing z with
  | zero => rw [seed,decide_eq_false (by omega)]
  | succ t ih =>
    rw [law,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]
    rfl

private theorem left_end (x : Orbit) (seed : Seed x) (law : Law x) (t : Nat) :
    x t (-(t:Int))=true := by
  induction t with
  | zero => simpa using seed 0
  | succ t ih =>
    rw [law,exterior x seed law t _ (Or.inl (by omega)),
      exterior x seed law t _ (Or.inl (by omega)),
      show -((t+1:Nat):Int)+1= -(t:Int) by omega,ih]
    rfl

/-- Distinct black points inside the genuine single-seed spacetime triangle
through age 2*(3^n-1), including both endpoint ages. -/
theorem black_triangle (x : Orbit) (seed : Seed x) (law : Law x) (n : Nat) :
    ∃f : Nat→Site, (∀i,i<4^n → (f i).time≤2*radius n ∧
      -((f i).time:Int)≤(f i).pos ∧ (f i).pos≤((f i).time:Int) ∧
      x (f i).time (f i).pos=true) ∧
      (∀i,i<4^n → ∀j,j<4^n → f i=f j → i=j) := by
  let p : Site:=⟨radius n,-(radius n:Int)⟩
  obtain ⟨f,ok,inj⟩:=black_square x law n p (Nat.le_refl _) (left_end x seed law _)
  refine ⟨f,?_,inj⟩
  intro i hi
  obtain ⟨hit,b0,b1,b2,b3⟩:=ok i hi
  change (f i).time≤radius n+radius n at b1
  have within : -((f i).time:Int)≤(f i).pos ∧ (f i).pos≤((f i).time:Int) := by
    apply Classical.byContradiction
    intro bad
    have outside:=exterior x seed law (f i).time (f i).pos (by omega)
    exact Bool.noConfusion (hit.symm.trans outside)
  exact ⟨by omega,within.1,within.2,hit⟩

end Rule30BlackSingleton
#print axioms Rule30BlackSingleton.black_triangle
