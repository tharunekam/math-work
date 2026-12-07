module

prelude
public import CoreFibModPeriod
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core.FibModPeriod

abbrev L (a n : Nat) := fib (a+n)*fib (n+1)
abbrev R (a n : Nat) := fib (a+n+1)*fib n

/-- Consecutive Fibonacci determinants with fixed difference alternate in sign. -/
theorem determinant (a k : Nat) :
    L a (2*k) = R a (2*k) + fib a ∧
    R a (2*k+1) = L a (2*k+1) + fib a := by
  have flip (n : Nat) : L a (n+1) + L a n = R a (n+1) + R a n := by
    unfold L R
    change fib (a+n+1)*fib (n+2) + fib (a+n)*fib (n+1) =
      fib ((a+n)+2)*fib (n+1) + fib (a+n+1)*fib n
    rw [recur n, recur (a+n), Nat.mul_add, Nat.add_mul]
    omega
  induction k with
  | zero =>
    have h : L a 0 = R a 0 + fib a := by
      change fib a*1 = fib (a+1)*0+fib a
      simp
    exact ⟨h, by have f:=flip 0; change L a 1 + L a 0 = R a 1 + R a 0 at f; change R a 1=L a 1+fib a; omega⟩
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega]
    have h:=flip (2*k+1)
    change L a (2*k+2) + L a (2*k+1) = R a (2*k+2) + R a (2*k+1) at h
    have e : L a (2*k+2)=R a (2*k+2)+fib a := by omega
    have h':=flip (2*k+2)
    exact ⟨e,by omega⟩

private theorem multiple_zero (d t : Nat) : Cong d (d*t) 0 := by
  simp [Cong]

private theorem add_vanish {d a b : Nat} (h : Cong d a 0) : Cong d (a+b) b := by
  exact (add_cong h (rfl : Cong d b b)).trans (by rw [Nat.zero_add])

private theorem square_of_sum_zero {a b d : Nat} (h : Cong d (a+b) 0) :
    Cong d (a*a) (b*b) := by
  have hm (x : Nat) : Cong d ((a+b)*x) 0 := by
    exact (mul_cong h (rfl : Cong d x x)).trans (by rw [Nat.zero_mul])
  have ident : (a+b)*b+a*a=(a+b)*a+b*b := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm b a]
    omega
  exact (add_vanish (hm b)).symm.trans ((congrArg (fun x=>x%d) ident).trans
    (add_vanish (hm a)))

/-- Reflection about any even complete index preserves squared Fibonacci residues. -/
theorem square_reflect (k j : Nat) (hj : j ≤ 2*k) :
    Cong (fib (2*k)) (fib (2*k-j)^2) (fib j^2) := by
  let m:=2*k
  let a:=m-j
  have hj' : a+j=m := by dsimp [a,m]; omega
  have unit := unit_square k
  let u:=fib (m+1)
  change Cong (fib m) (fib a^2) (fib j^2)
  rw [Nat.pow_two, Nat.pow_two]
  suffices Cong (fib m) (fib a*fib a) ((u*fib j)*(u*fib j)) by
    exact this.trans (by
      rw [show (u*fib j)*(u*fib j)=(u*u)*(fib j*fib j) by
        simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]]
      exact (mul_cong unit (rfl : Cong (fib m) (fib j*fib j) _)).trans (by rw [Nat.one_mul]))
  cases Nat.mod_two_eq_zero_or_one j with
  | inl e =>
    have h:=(determinant a (j/2)).1
    rw [show 2*(j/2)=j by omega] at h
    unfold L R at h
    rw [hj'] at h
    have hz : Cong (fib m) ((u*fib j)+fib a) 0 := by
      change (fib (m+1)*fib j+fib a)%fib m=0%fib m
      rw [←h]
      exact multiple_zero _ _
    exact (square_of_sum_zero hz).symm
  | inr e =>
    have h:=(determinant a (j/2)).2
    rw [show 2*(j/2)+1=j by omega] at h
    unfold L R at h
    rw [hj'] at h
    have z : Cong (fib m) (u*fib j) (fib a) := by
      change (fib (m+1)*fib j)%fib m=fib a%fib m
      rw [h]
      exact add_vanish (multiple_zero _ _)
    exact (mul_cong z z).symm

/-- Reflection about a double even period preserves every odd Fibonacci row. -/
theorem odd_reflect (k j : Nat) (hj : j≤4*k) (odd : j%2=1) :
    Cong (fib (2*k)) (fib (4*k-j)) (fib j) := by
  let a:=4*k-j
  have h:=(determinant a (j/2)).2
  rw [show 2*(j/2)+1=j by omega] at h
  unfold L R at h
  rw [show a+j=4*k by dsimp [a];omega] at h
  have z : Cong (fib (2*k)) (fib (4*k)*fib (j+1)) 0 := by
    exact (mul_cong (double_period k 0) (rfl : Cong (fib (2*k)) (fib (j+1)) _)).trans
      (by change (0*fib (j+1))%_=0%_;rw [Nat.zero_mul])
  have o : Cong (fib (2*k)) (fib (4*k+1)*fib j) (fib j) := by
    exact (mul_cong (double_period k 1) (rfl : Cong (fib (2*k)) (fib j) _)).trans
      (by change (1*fib j)%_=fib j%_; rw [Nat.one_mul])
  rw [h] at o
  exact (add_vanish z).symm.trans o

#print axioms determinant
#print axioms square_reflect
#print axioms odd_reflect

end A154258.ResidueCertificate.Core.FibModPeriod
