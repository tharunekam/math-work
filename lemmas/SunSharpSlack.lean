prelude
import lemmas.SunBalancedPowers
import lemmas.SunPrimitiveOffsetSharp
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.Grind
import Init.GrindInstances
import Init.Omega

namespace SunSharpSlack
open SunPrimitiveOffsetBound SunPrimitiveOffsetSharp

private theorem coefficient {t L : Nat} (h : 328*t≤L) (Lpos : 0<L) :
    (41*t)*(L+2)^2 ≤ (41*t+1)*L^2 := by
  have had : 164*t*(L+1) ≤ L*L := calc
    164*t*(L+1) ≤ 164*t*(2*L) := Nat.mul_le_mul_left _ (by omega)
    _ = (328*t)*L := by grind
    _ ≤ L*L := Nat.mul_le_mul_right _ h
  calc
    (41*t)*(L+2)^2 = (41*t)*L^2 + 164*t*(L+1) := by grind
    _ ≤ (41*t)*L^2 + L*L := Nat.add_le_add_left had _
    _ = (41*t+1)*L^2 := by grind

private theorem sq_ratio {t L z x : Nat} (size : 328*t≤L) (Lpos : 0<L)
    (upper : L*z≤(L+2)*x) : 41*t*z^2 ≤ (41*t+1)*x^2 := by
  apply Nat.le_of_mul_le_mul_left (c:=L^2) _ (Nat.pow_pos Lpos)
  calc
    L^2*(41*t*z^2) = (41*t)*(L*z)^2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (41*t)*((L+2)*x)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)
    _ = ((41*t)*(L+2)^2)*x^2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ ((41*t+1)*L^2)*x^2 := Nat.mul_le_mul_right _ (coefficient size Lpos)
    _ = L^2*((41*t+1)*x^2) := by ac_rfl

private theorem odd_square {x : Nat} (h : x%2=1) : x^2%8=1 := by
  have h8 : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h|h|h|h <;> rw [h] <;> decide

private theorem below_boundaries {x m : Nat} (hx : 3≤x) (hm : x<m) : x^2+6 < m^2 := by
  have comp := Nat.pow_le_pow_left (by omega : x+1≤m) 2
  have exp : (x+1)^2=x^2+2*x+1 := by grind
  omega

/-- For every lower input cutoff and every accuracy 1/(100*t), there is a
represented 7 mod 8 input whose maximum admissible offset leaves strictly
more than 59/100-1/(100*t) of the input in the free squares. -/
theorem arbitrarily_large_sharp (t K : Nat) (ht : 0<t) :
    ∃ n M, K<n ∧ n%8=7 ∧ Represented n ∧ IsMaximum n M ∧
      59*t*n < 100*t*(n-M)+n := by
  let L := 400*(t+1)
  have Lpos : 0<L := by dsimp [L]; omega
  obtain ⟨b,k,hb,hk,nearA,nearB⟩ := SunMultiplicative.balanced_powers L (K+2*L+10) Lpos
  have kp : 1≤k := by omega
  obtain ⟨d,dk⟩ := Nat.exists_eq_add_of_le kp
  have dk' : k=d+1 := by omega
  let A := 2*3^b
  let B := 5^k
  let m := min A B
  let z := max A B
  let x := 2*(m/2)-1
  let n := x^2+6
  let M := 9^b+4*25^d
  have Amin : K+2*L+10 < A := by
    have pp := Nat.lt_pow_self (n:=b) (a:=3) (by decide)
    dsimp [A]; omega
  have Bmin : K+2*L+10 < B := Nat.lt_trans hk (Nat.lt_pow_self (by decide))
  have hmin : K+2*L+10 < m := Nat.lt_min.mpr ⟨Amin,Bmin⟩
  have xlower : m≤x+2 := by dsimp [x]; omega
  have xupper : x<m := by dsimp [x]; omega
  have odd : x%2=1 := by dsimp [x]; omega
  have approx : L*z ≤ (L+1)*m := by
    by_cases h : A≤B
    · simpa only [z,m,Nat.max_eq_right h,Nat.min_eq_left h] using Nat.le_of_lt nearB
    · have h' := Nat.le_of_lt (Nat.lt_of_not_ge h)
      simpa only [z,m,Nat.max_eq_left h',Nat.min_eq_right h'] using Nat.le_of_lt nearA
  have closer : L*z ≤ (L+2)*x := calc
    L*z ≤ (L+1)*(x+2) := Nat.le_trans approx (Nat.mul_le_mul_left _ xlower)
    _ = L*x+x+2*(L+1) := by grind
    _ ≤ L*x+x+x := Nat.add_le_add_left (by omega : 2*(L+1)≤x) _
    _ = (L+2)*x := by grind
  have sharp := sq_ratio (t:=t) (L:=L) (by dsimp [L]; omega) Lpos closer
  have abnd : A^2=4*9^b := by
    dsimp [A]; rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm b 2,Nat.pow_mul]
  have bbnd : B^2=25^(d+1) := by
    dsimp [B]; rw [dk',←Nat.pow_mul,Nat.mul_comm (d+1) 2,Nat.pow_mul]
  have below := below_boundaries (by omega : 3≤x) xupper
  have nA : n < 4*9^b := by
    rw [←abnd]; exact Nat.lt_of_lt_of_le below (Nat.pow_le_pow_left (Nat.min_le_left _ _) _)
  have nB : n < 25^(d+1) := by
    rw [←bbnd]; exact Nat.lt_of_lt_of_le below (Nat.pow_le_pow_left (Nat.min_le_right _ _) _)
  have A_z : A^2≤z^2 := Nat.pow_le_pow_left (Nat.le_max_left _ _) _
  have B_z : B^2≤z^2 := Nat.pow_le_pow_left (Nat.le_max_right _ _) _
  have M_z : 100*M≤41*z^2 := by
    rw [abnd] at A_z
    rw [bbnd,Nat.pow_succ] at B_z
    dsimp [M]; omega
  have Ms : (100*t)*M ≤ (41*t+1)*x^2 := calc
    (100*t)*M = t*(100*M) := by ac_rfl
    _ ≤ t*(41*z^2) := Nat.mul_le_mul_left t M_z
    _ = 41*t*z^2 := by ac_rfl
    _ ≤ (41*t+1)*x^2 := sharp
  have fitx : M≤x^2 := Nat.le_of_mul_le_mul_left (Nat.le_trans Ms
    (Nat.mul_le_mul_right _ (by omega : 41*t+1≤100*t))) (by omega)
  have fit : M≤n := by dsimp [n]; omega
  have isMax : IsMaximum n M := aligned_maximum nA nB fit
  have nx : K<n := by
    have bigx := Nat.le_self_pow (by decide : 2 ≠ 0) x
    dsimp [n]; omega
  have n8 : n%8=7 := by
    dsimp [n]; rw [Nat.add_mod,odd_square odd]
  have repr : Represented n := by
    refine ⟨0,0,0,0,x,2,?_⟩
    change x^2+6=1+1+x^2+4; omega
  refine ⟨n,M,nx,n8,repr,isMax,?_⟩
  have strict : (100*t)*M<(41*t+1)*n :=
    Nat.lt_of_le_of_lt Ms (Nat.mul_lt_mul_of_pos_left (by dsimp [n]; omega) (by omega))
  have whole : (100*t)*(n-M)+(100*t)*M=(100*t)*n := by
    rw [←Nat.mul_add,Nat.sub_add_cancel fit]
  rw [Nat.add_mul,Nat.one_mul] at strict
  simp only [Nat.mul_assoc] at whole strict ⊢
  omega

#print axioms arbitrarily_large_sharp
end SunSharpSlack
