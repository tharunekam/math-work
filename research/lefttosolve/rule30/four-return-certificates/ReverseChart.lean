prelude
import Init.Omega

namespace Rule30ReverseChart

structure Law (R : Nat → Nat → Bool) : Prop where
  edge : ∀ t, R 0 t = true
  first : ∀ t, R 1 (t+1) = !R 1 t
  tick : ∀ j t, R (j+2) (t+1) = (R (j+2) t ^^ (R (j+1) t || R j t))

def a (R : Nat → Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => false
  | i+1 => R (2*i+1) (t+i)

def b (R : Nat → Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => true
  | i+1 => R (2*i+2) (t+i)

def nextA (u v : Nat → Bool) : Nat → Bool
  | 0 => false
  | i+1 => u (i+1) ^^ (u i || v i)

def nextB (u v : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => v (i+1) ^^ (nextA u v (i+1) || v i)

private theorem cancel (u v : Bool) : ((u ^^ v) ^^ v) = u := by
  cases u <;> cases v <;> rfl

private theorem swapped (u v w : Bool) : ((u ^^ (v || w)) ^^ (w || v)) = u := by
  cases u <;> cases v <;> cases w <;> rfl

theorem reverseA {R : Nat → Nat → Bool} (h : Law R) (t i : Nat) :
    nextA (a R (t+1)) (b R (t+1)) i = a R t i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero =>
      change (R 1 (t+1) ^^ true) = R 1 t
      rw [h.first]
      cases R 1 t <;> rfl
    | succ k =>
      change (R (2*(k+1)+1) (t+1+(k+1)) ^^
        (R (2*k+1) (t+1+k) || R (2*k+2) (t+1+k))) = R (2*(k+1)+1) (t+(k+1))
      rw [show t+1+k = t+(k+1) by omega,
          show t+1+(k+1) = (t+(k+1))+1 by omega,
          show 2*(k+1)+1 = (2*k+1)+2 by omega, h.tick]
      exact swapped _ _ _

theorem reverseB {R : Nat → Nat → Bool} (h : Law R) (t i : Nat) :
    nextB (a R (t+1)) (b R (t+1)) i = b R t i := by
  cases i with
  | zero => rfl
  | succ i =>
    change (b R (t+1) (i+1) ^^
      (nextA (a R (t+1)) (b R (t+1)) (i+1) || b R (t+1) i)) = b R t (i+1)
    rw [reverseA h]
    cases i with
    | zero =>
      change (R 2 (t+1) ^^ (R 1 t || true)) = R 2 t
      rw [h.tick 0 t, h.edge]
      exact cancel _ _
    | succ k =>
      change (R (2*(k+1)+2) (t+1+(k+1)) ^^
        (R (2*(k+1)+1) (t+(k+1)) || R (2*k+2) (t+1+k))) = R (2*(k+1)+2) (t+(k+1))
      rw [show t+1+k = t+(k+1) by omega,
          show t+1+(k+1) = (t+(k+1))+1 by omega,
          show 2*(k+1)+2 = (2*k+2)+2 by omega,
          show 2*(k+1)+1 = (2*k+2)+1 by omega, h.tick]
      exact cancel _ _

end Rule30ReverseChart
#print axioms Rule30ReverseChart.reverseA
#print axioms Rule30ReverseChart.reverseB
