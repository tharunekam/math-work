prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erdos77Array

/-- Indices x,y represent positive shifted clique sizes x+1,y+1.
The polynomial correction supplies the fixed-opposite-index bonus. -/
def weight (h : Nat → Nat) (a b : Nat) := a*b*h (min a b)
def model (h : Nat → Nat) (x y : Nat) := weight h (x+1) (y+1)+2*x*y+1

theorem model_symm (h : Nat → Nat) (x y : Nat) : model h x y=model h y x := by
  simp only [model,weight,Nat.min_comm (x+1),Nat.mul_comm (x+1) (y+1)]
  rw [show 2*x*y=2*y*x by simp only [Nat.mul_comm,Nat.mul_left_comm]]

theorem superadditive_bonus (h : Nat → Nat) (mono : ∀i j,i≤j → h i≤h j) (x z y : Nat) (yp : 1≤y) :
    model h x y+model h z y+y≤model h (x+z+1) y := by
  let u:=h (min ((x+z+1)+1) (y+1))
  have l:=Nat.mul_le_mul_left ((x+1)*(y+1)) (mono (min (x+1) (y+1)) (min ((x+z+1)+1) (y+1)) (by omega))
  have r:=Nat.mul_le_mul_left ((z+1)*(y+1)) (mono (min (z+1) (y+1)) (min ((x+z+1)+1) (y+1)) (by omega))
  have s : weight h (x+1) (y+1)+weight h (z+1) (y+1)≤weight h ((x+z+1)+1) (y+1) := by
    change _ ≤ ((x+z+1)+1)*(y+1)*u
    rw [show (x+z+1)+1=(x+1)+(z+1) by omega,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add l r
  have correction : 2*(x+z+1)*y=2*x*y+2*z*y+2*y := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.add_mul]
  unfold model
  rw [correction]
  omega

private theorem diagonal (h : Nat → Nat) (n : Nat) (hn : 7≤n) (step : 4*h (n+1)≤7*h n) :
    (n+1)*(n+1)*h (n+1)≤n*(n+1)*h n+(n+1)*n*h n := by
  have scale : 7*(n+1)≤8*n := by omega
  have chain : 4*((n+1)*(n+1)*h (n+1))≤8*(n*(n+1)*h n) := by
    calc
      _ = ((n+1)*(n+1))*(4*h (n+1)) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ ((n+1)*(n+1))*(7*h n) := Nat.mul_le_mul_left _ step
      _ = (7*(n+1))*((n+1)*h n) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ (8*n)*((n+1)*h n) := Nat.mul_le_mul_right _ scale
      _ = _ := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [Nat.mul_comm (n+1) n]
  omega

private theorem rectangle (h : Nat → Nat) (a b : Nat) (ap : 7≤a) (ab : a<b)
    (step : 4*h (a+1)≤7*h a) :
    (a+1)*(b+1)*h (a+1)≤a*(b+1)*h a+(a+1)*b*h (a+1) := by
  have step2 : h (a+1)≤2*h a := by omega
  have coeff : 2*(a+1)≤a*(b+1) := by
    have h:=Nat.mul_le_mul_left a (show 3≤b+1 by omega)
    omega
  have diff : (a+1)*h (a+1)≤a*(b+1)*h a := by
    calc
      _ ≤ (a+1)*(2*h a) := Nat.mul_le_mul_left _ step2
      _ = (2*(a+1))*h a := by simp only [Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ coeff
  rw [Nat.mul_succ,Nat.add_mul]
  omega

/-- The same Pascal upper inequality as the ordinary Ramsey recurrence
holds throughout the two-dimensional tail, despite arbitrary slow or
fast stretches in the common one-dimensional weight sequence. -/
theorem pascal_tail (h : Nat → Nat) (step : ∀n,7≤n → 4*h (n+1)≤7*h n)
    (x y : Nat) (hx : 7≤x) (hy : 7≤y) :
    model h x y≤model h (x-1) y+model h x (y-1) := by
  have baseline (a b : Nat) (ha : 7≤a) (hb : 7≤b) :
      weight h (a+1) (b+1)≤weight h a (b+1)+weight h (a+1) b := by
    by_cases eq:a=b
    · subst b
      simpa [weight,Nat.min_eq_left,Nat.min_eq_right] using diagonal h a ha (step a ha)
    · by_cases ab:a<b
      · simpa [weight,Nat.min_eq_left (show a+1≤b+1 by omega),Nat.min_eq_left (show a≤b+1 by omega),
          Nat.min_eq_left (show a+1≤b by omega)] using rectangle h a b ha ab (step a ha)
      · have e:=rectangle h b a hb (by omega) (step b hb)
        unfold weight
        rw [Nat.min_eq_right (show b+1≤a+1 by omega),Nat.min_eq_right (show b+1≤a by omega),Nat.min_eq_right (show b≤a+1 by omega)]
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using e
  have old:=baseline x y hx hy
  have corr : 2*x*y+1≤(2*(x-1)*y+1)+(2*x*(y-1)+1) := by
    have h₁ : 2*x*y=2*(x-1)*y+2*y := by
      rw [←Nat.add_mul]
      exact congrArg (fun t => t*y) (show 2*x=2*(x-1)+2 by omega)
    have h₂ : 2*y≤2*x*(y-1)+1 := by
      have u:=Nat.mul_le_mul_right (y-1) (show 4≤2*x by omega)
      omega
    omega
  unfold model
  rw [show (x-1)+1=x by omega,show (y-1)+1=y by omega]
  omega

end Erdos77Array

#print axioms Erdos77Array.model_symm
#print axioms Erdos77Array.superadditive_bonus
#print axioms Erdos77Array.pascal_tail
