prelude
import RamseyOverlapArithmetic
import Init.Data.Nat.Lemmas
import Init.Data.AC
import Init.Omega

namespace Erdos77Fractional

/-- A rational degree ceiling is applied before division.  Thus the
mixed-neighbor product retains fractional improvements in the constant. -/
theorem rectangle_ratio (n D p s r b : Nat) (positive : 0<D) (sp : s≤p)
    (sum : r+b=n) (hr : s*r≤p*D) (hb : s*b≤p*D) (mixed : r*b≤n*D) :
    s*(p-s)*n≤p*p*D := by
  have rect := Erdos77Overlap.rectangle (s*r) (s*b) (p*D) hr hb
  rw [←Nat.mul_add,sum] at rect
  have bound : s*r*(s*b)≤s*s*(n*D) := by
    calc
      _ = s*s*(r*b) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ mixed
  have both := Nat.le_trans rect (Nat.add_le_add_left bound (p*D*(p*D)))
  have l : p*D*(s*n)=(p*s*n)*D := by ac_rfl
  have rr : p*D*(p*D)+s*s*(n*D)=(p*p*D+s*s*n)*D := by
    rw [Nat.add_mul]; ac_rfl
  rw [l,rr] at both
  have paid := Nat.le_of_mul_le_mul_right both positive
  have eq : p*s*n=s*(p-s)*n+s*s*n := by
    calc
      _ = ((p-s)+s)*s*n := by rw [show p-s+s=p by omega]
      _ = _ := by rw [Nat.add_mul,Nat.add_mul]; ac_rfl
  omega

/-- Passing from the order of a maximal avoiding graph to Ramsey
numbers preserves the rational coefficient. -/
theorem critical_fraction (R T p s : Nat) (base : 1≤R) (top : 2≤T) (sp : s≤p)
    (bound : s*(p-s)*(T-2)≤p*p*(R-1)) : s*(p-s)*T≤p*p*R := by
  let t := p-s
  have split : s+t=p := by dsimp [t]; omega
  have sq : p*p=s*s+2*(s*t)+t*t := by
    calc
      _ = (s+t)*(s+t) := by rw [split]
      _ = _ := by simp only [Nat.add_mul,Nat.mul_add,Nat.two_mul]; ac_rfl
  have room : s*t*2≤p*p := by rw [Nat.mul_comm (s*t) 2]; omega
  change s*t*T≤p*p*R
  calc
    _ = s*t*(T-2)+s*t*2 := by rw [←Nat.mul_add,show T-2+2=T by omega]
    _ ≤ p*p*(R-1)+p*p := Nat.add_le_add bound room
    _ = _ := by rw [←Nat.mul_succ,show (R-1).succ=R by omega]

/-- A trace threshold satisfying the rational ceiling on the clique
size yields the same rational ceiling on the total degree. -/
theorem rational_degree (m L H k t D a b : Nat) (mk : m<k)
    (cut : a*(m+1)≤b*(t+1)) (small : (t+1)*(L+k)≤D) (large : H*(t+1)≤m*D) :
    a*(m+L+H)≤b*D := by
  have before : (m+L)*(t+1)≤D := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show m+L≤L+k by omega)) small
  have sum := Nat.add_le_add before large
  rw [←Nat.add_mul,show D+m*D=(m+1)*D by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]] at sum
  have scaled := Nat.mul_le_mul_left a sum
  have endc := Nat.mul_le_mul_right D cut
  have factor : a*((m+L+H)*(t+1))=(a*(m+L+H))*(t+1) := by ac_rfl
  have budget : a*((m+1)*D)=(a*(m+1))*D := by ac_rfl
  rw [factor,budget] at scaled
  rw [show b*(t+1)*D=b*D*(t+1) by ac_rfl] at endc
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans scaled endc) (by omega)

private theorem expanded_square (x z : Nat) :
    4*x*(x+z)≤(x+(x+z))*(x+(x+z)) := by
  calc
    _ ≤ 4*x*(x+z)+z*z := Nat.le_add_right _ _
    _ = _ := by
      rw [show 4=1+1+1+1 by decide]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
      ac_rfl

/-- The entire optimized family of ceilings has the same floor 4.
This includes nonintegral maximum-degree caps. -/
theorem floor_four (a b : Nat) (good : a≤b) : 4*a*(b-a)≤b*b := by
  let t := b-a
  have split : a+t=b := by dsimp [t]; omega
  change 4*a*t≤b*b
  by_cases side : a≤t
  · have h := expanded_square a (t-a)
    rw [show a+(t-a)=t by omega,split] at h
    exact h
  · have h := expanded_square t (a-t)
    rw [show t+(a-t)=a by omega,show t+a=b by omega] at h
    exact Nat.le_trans (show 4*a*t≤4*t*a by rw [Nat.mul_right_comm]) h

/-- Every increasing integer model with consecutive multiplier at most
four satisfies every one of these constraints, at every possible level. -/
theorem scalar_model (a b X Y : Nat) (good : a≤b) (step : Y≤4*X) :
    a*(b-a)*Y≤b*b*X := by
  calc
    _ ≤ a*(b-a)*(4*X) := Nat.mul_le_mul_left _ step
    _ = (4*a*(b-a))*X := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right X (floor_four a b good)

/-- Equality is arithmetically feasible at every rational degree ceiling
at least two. This supplies integer counts without asserting graph realization. -/
theorem saturating_counts (a p : Nat) (large : 2*a≤p) :
    let D := a*(p-a)
    let r := p*(p-a)
    let b := a*p
    let n := p*p
    r+b=n ∧ a*r=p*D ∧ a*b≤p*D ∧ r*b=n*D ∧ a*(p-a)*n=p*p*D := by
  dsimp only
  have enough : a≤p-a := by omega
  refine ⟨?_,by ac_rfl,?_,by ac_rfl,by ac_rfl⟩
  · rw [Nat.mul_comm a p,←Nat.mul_add,show p-a+a=p by omega]
  · calc
      _ = (a*p)*a := by ac_rfl
      _ ≤ (a*p)*(p-a) := Nat.mul_le_mul_left _ enough
      _ = _ := by ac_rfl

/-- At or above half-width, the weighted-moment projection allows all
4^k low-trace vertices, for every permitted integer tilt. -/
theorem half_width (k t h : Nat) (positive : 0<h) (half : k≤2*t) :
    4^k*h^(2*(k-t))≤(h+1)^(2*k) := by
  have floor := floor_four 1 (h+1) (by omega)
  have amgm : 4*h≤(h+1)*(h+1) := by
    simpa only [Nat.mul_one,Nat.add_sub_cancel] using floor
  have pow := Nat.pow_le_pow_left amgm k
  have aa : ((h+1)*(h+1))^k=(h+1)^(2*k) := by rw [Nat.pow_mul,Nat.pow_succ,Nat.pow_one]
  rw [Nat.mul_pow 4 h k,aa] at pow
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by omega))) pow

theorem scalar_trace_counterexample (k t h D : Nat) (positive : 0<h) (half : k≤2*t)
    (under : D<4^k) : ∃ L, L*h^(2*(k-t))≤(h+1)^(2*k) ∧ D<L :=
  ⟨4^k,half_width k t h positive half,under⟩

end Erdos77Fractional

#print axioms Erdos77Fractional.floor_four
#print axioms Erdos77Fractional.scalar_model
#print axioms Erdos77Fractional.rectangle_ratio
#print axioms Erdos77Fractional.critical_fraction
#print axioms Erdos77Fractional.rational_degree

#print axioms Erdos77Fractional.saturating_counts
#print axioms Erdos77Fractional.half_width
#print axioms Erdos77Fractional.scalar_trace_counterexample
