prelude
import Init.Omega
import PairTransfer

namespace Rule30WindowRecovery
open Rule30SharpFlipTransfer (Orbit Law tick)

private theorem cancel_left : ∀ l m c r : Bool, tick l c r = tick m c r → l = m := by decide

/-- A center trace of length d+1 and its right trace of length d recover the western depth d. -/
theorem western_recovery (x y : Orbit) (hx : Law x) (hy : Law y)
    (a d : Nat) (z : Int)
    (hc : ∀ i, i ≤ d → x (a+i) z = y (a+i) z)
    (hr : ∀ i, i < d → x (a+i) (z+1) = y (a+i) (z+1)) :
    x a (z-(d:Int)) = y a (z-(d:Int)) := by
  induction d generalizing z with
  | zero => simpa using hc 0 (Nat.le_refl 0)
  | succ d ih =>
    have hl (i : Nat) (hi : i ≤ d) : x (a+i) (z-1) = y (a+i) (z-1) := by
      have h := hc (i+1) (by omega)
      rw [show a+(i+1)=a+i+1 by omega, hx (a+i) z, hy (a+i) z] at h
      rw [hc i (by omega), hr i (by omega)] at h
      exact cancel_left _ _ _ _ h
    have hm (i : Nat) (hi : i<d) :
        x (a+i) (z-1+1) = y (a+i) (z-1+1) := by
      rw [show z-1+1=z by omega]
      exact hc i (by omega)
    have h := ih (z-1) hl hm
    simpa only [show z-1-(d:Int)=z-((d+1:Nat):Int) by omega] using h

private theorem copy_right (x : Orbit) (law : Law x) (t j : Nat) (z : Int)
    (hl : x t (z+(j:Int)) = false) (hc : x t (z+((j+1:Nat):Int)) = false) :
    x (t+1) (z+((j+1:Nat):Int)) = x t (z+((j+2:Nat):Int)) := by
  rw [law t (z+((j+1:Nat):Int)), show z+((j+1:Nat):Int)-1=z+(j:Int) by omega,
    show z+((j+1:Nat):Int)+1=z+((j+2:Nat):Int) by omega, hl, hc]
  cases x t (z+((j+2:Nat):Int)) <;> rfl

/-- Under a white center, the first eastern black propagates one step west to distance one. -/
theorem white_front (x : Orbit) (law : Law x) (a m : Nat) (z : Int)
    (seed : ∀ j, j<m → x a (z+(j:Int))=false)
    (hit : x a (z+(m:Int))=true)
    (held : ∀ i, i<m → x (a+i) z=false) (t : Nat) (ht : t<m) :
    (∀ j, j<m-t → x (a+t) (z+(j:Int))=false) ∧
      x (a+t) (z+((m-t:Nat):Int))=true := by
  induction t with
  | zero => simpa using And.intro seed hit
  | succ t ih =>
    have old := ih (by omega)
    have go (j : Nat) (hj : j+1<m-t) :
        x (a+t+1) (z+((j+1:Nat):Int)) = x (a+t) (z+((j+2:Nat):Int)) :=
      copy_right x law (a+t) j z (old.1 j (by omega)) (old.1 (j+1) hj)
    constructor
    · intro j hj
      cases j with
      | zero => simpa using held (t+1) ht
      | succ j =>
        rw [show a+(t+1)=a+t+1 by omega, go j (by omega)]
        exact old.1 _ (by omega)
    · let j := m-(t+1)-1
      have h1 : j+1 = m-(t+1) := by dsimp [j]; omega
      have h2 : j+2 = m-t := by dsimp [j]; omega
      have eq := go j (by omega)
      rw [h1,h2] at eq
      rw [show a+(t+1)=a+t+1 by omega, eq]
      exact old.2

/-- Once the right neighbor is black it stays black while the center remains white. -/
theorem white_latch (x : Orbit) (law : Law x) (a n : Nat) (z : Int)
    (held : ∀ i, i<n → x (a+i) z=false) (hit : x a (z+1)=true) :
    x (a+n) (z+1)=true := by
  induction n with
  | zero => simpa using hit
  | succ n ih =>
    have prev := ih (fun i hi => held i (by omega))
    rw [show a+(n+1)=a+n+1 by omega, law (a+n) (z+1), show z+1-1=z by omega,
      held n (by omega), prev]
    cases x (a+n) (z+1+1) <;> rfl

end Rule30WindowRecovery
#print axioms Rule30WindowRecovery.western_recovery
#print axioms Rule30WindowRecovery.white_front
#print axioms Rule30WindowRecovery.white_latch
