import Init

namespace MO511399.Recurrence

structure Rep where
  u : Int
  v : Int

def mul (k : Int) (x y : Rep) : Rep :=
  ⟨x.u+y.u+k*x.u*y.u+x.v*y.v,
   x.v+y.v+k*(x.u*y.v+y.u*x.v+x.v*y.v)⟩

def power (k : Int) : Nat → Rep
  | 0 => ⟨0,0⟩
  | n+1 => mul k (power k n) ⟨0,1⟩

def eval (x : Rep) : Int := 2*x.u+x.v
def slope (k : Int) (n : Nat) : Int := eval (power k n)
def defect (k : Int) (x : Rep) : Int := 2*x.u+x.v+k*x.u^2+k*x.u*x.v-x.v^2

theorem mul_assoc (k : Int) (x y z : Rep) :
    mul k (mul k x y) z = mul k x (mul k y z) := by
  obtain ⟨a,b⟩ := x; obtain ⟨c,d⟩ := y; obtain ⟨e,f⟩ := z
  simp [mul]
  constructor <;> grind

theorem power_add (k : Int) (m n : Nat) :
    power k (m+n) = mul k (power k m) (power k n) := by
  induction n with
  | zero =>
    simp [power, mul]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [power, ih, mul_assoc]

theorem power_defect (k : Int) (n : Nat) : defect k (power k n) = 0 := by
  induction n with
  | zero => simp [power, defect]
  | succ n ih =>
    simp only [power, defect, mul] at *
    grind

theorem composition (k : Int) (x y : Rep) (hy : defect k y = 0) :
    eval (mul k (mul k x y) y) + eval x =
      k*eval (mul k x y)*eval y + 2*eval (mul k x y) + 2*eval y := by
  simp only [eval,defect,mul] at *
  grind

theorem index_mutation (k : Int) (m n : Nat) :
    slope k ((m+n)+n) + slope k m =
      k*slope k (m+n)*slope k n + 2*slope k (m+n) + 2*slope k n := by
  unfold slope
  rw [power_add k (m+n) n, power_add k m n]
  exact composition k (power k m) (power k n) (power_defect k n)

theorem initial_zero (k : Int) : slope k 0 = 0 := by simp [slope,eval,power]
theorem initial_one (k : Int) : slope k 1 = 1 := by simp [slope,eval,power,mul]

theorem recurrence (k : Int) (m : Nat) :
    slope k (m+2) = (k+2)*slope k (m+1) - slope k m + 2 := by
  have h := index_mutation k m 1
  rw [initial_one] at h
  grind

#print axioms index_mutation
#print axioms recurrence
end MO511399.Recurrence
