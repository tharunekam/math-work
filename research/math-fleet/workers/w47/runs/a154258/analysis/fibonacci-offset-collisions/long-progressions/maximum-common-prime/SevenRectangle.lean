import SeparatedProgressions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.MaximumCommonPrime
open A154258.SeparatedProgressions A154258.ShiftDifference A154258.CommonPattern

/-- All distinct earlier Fibonacci values lie at least a third of the last value below it. -/
theorem fib_gap_ratio {i j : ℕ} (lt : Nat.fib i<Nat.fib j) :
    Nat.fib j≤3*(Nat.fib j-Nat.fib i) := by
  have ij : i<j := by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.fib_mono h)) lt
  by_cases big : 4≤j
  · let t:=j-3
    have jj : j=t+3 := by dsimp [t]; omega
    have pi := Nat.fib_mono (show i≤t+2 by omega)
    have m := Nat.fib_mono (show t≤t+1 by omega)
    have e : Nat.fib (t+2)=Nat.fib t+Nat.fib (t+1) := Nat.fib_add_two
    have e' : Nat.fib (t+3)=Nat.fib (t+1)+Nat.fib (t+2) := Nat.fib_add_two (n:=t+1)
    rw [jj]
    omega
  · have top : Nat.fib j≤2 := Nat.fib_mono (show j≤3 by omega)
    omega

private theorem square_ratio {x y : ℕ} (lt : x<y) (bd : y≤3*(y-x)) : y^2≤3*(y^2-x^2) := by
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  rw [et] at bd ⊢
  have xt : x≤2*t := by omega
  have small := Nat.mul_le_mul_right x xt
  have add : (x+t)^2=x^2+(2*x*t+t^2) := by ring
  rw [add,Nat.add_sub_cancel_left]
  nlinarith [small]

theorem no_ordinary_axis {i j k d : ℕ} (positive : 0<d)
    (step : Nat.fib j+d=Nat.fib k) (span : Nat.fib i+6*d=Nat.fib k) : False := by
  have bound := fib_gap_ratio (show Nat.fib j<Nat.fib k by omega)
  omega

theorem no_squared_axis {i j k d : ℕ} (positive : 0<d)
    (step : (Nat.fib j)^2+d=(Nat.fib k)^2) (span : (Nat.fib i)^2+6*d=(Nat.fib k)^2) : False := by
  have lt : Nat.fib j<Nat.fib k := by
    by_contra! bad
    have co := Nat.pow_le_pow_left bad 2
    omega
  have bound := square_ratio lt (fib_gap_ratio lt)
  omega

theorem seven_in_rectangle {x d K B : ℕ} (positive : 0<d) (hK : 6≤K)
    (hB : B<Nat.fib (K-3)) (cover : 6*d≤B)
    (allRows : ∀ h : Fin 7, Off (x+h.val*d)) :
    ∀ h : Fin 7, ∃ s t, InRect K s t ∧ shift s t=x+h.val*d := by
  classical
  choose s t ok eq using (show ∀ h : Fin 7, ∃ i j, Eligible i j ∧ shift i j=x+h.val*d from allRows)
  obtain ⟨r,_,rm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  obtain ⟨c,_,cm⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have v (h : Fin 7) : value s t h=x+h.val*d := eq h
  have close (i j : Fin 7) : value s t i≤value s t j+B := by
    rw [v i,v j]
    have top := Nat.mul_le_mul_right d (show i.val≤6 by omega)
    omega
  have shape := joint_reduction s t r c K B hK hB (fun h => (ok h).1) (fun h => (ok h).2.1)
    (fun h => rm h (Finset.mem_univ h)) (fun h => cm h (Finset.mem_univ h)) close
  have at0 : value s t 0=x := by simpa only [Fin.val_zero,Nat.zero_mul,Nat.add_zero] using v 0
  have at5 : value s t 5=x+5*d := v 5
  have at6 : value s t 6=x+6*d := v 6
  rcases shape with ⟨z,axis⟩ | ⟨z,axis⟩ | rect
  · have any (h : Fin 7) : ∃ i, value s t h=z+Nat.fib i := by
      rcases axis h with same|⟨i,_,a⟩
      · exact ⟨0,by simpa only [Nat.fib_zero,Nat.add_zero] using same⟩
      · exact ⟨i,a⟩
    obtain ⟨i,ei⟩ := any 0
    obtain ⟨j,ej⟩ := any 5
    obtain ⟨k,ek⟩ := any 6
    exact False.elim (no_ordinary_axis positive (by omega : Nat.fib j+d=Nat.fib k)
      (by omega : Nat.fib i+6*d=Nat.fib k))
  · obtain ⟨i,_,ei⟩ := axis 0
    obtain ⟨j,_,ej⟩ := axis 5
    obtain ⟨k,_,ek⟩ := axis 6
    exact False.elim (no_squared_axis positive (by omega : (Nat.fib j)^2+d=(Nat.fib k)^2)
      (by omega : (Nat.fib i)^2+6*d=(Nat.fib k)^2))
  · exact fun h => ⟨s h,t h,⟨ok h,(rect h).1,(rect h).2⟩,eq h⟩

#print axioms fib_gap_ratio
#print axioms no_ordinary_axis
#print axioms no_squared_axis
#print axioms seven_in_rectangle
end A154258.MaximumCommonPrime
