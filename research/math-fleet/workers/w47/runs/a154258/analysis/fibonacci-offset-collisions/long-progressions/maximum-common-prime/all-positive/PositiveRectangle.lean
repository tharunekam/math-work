import SevenRectangle
set_option maxHeartbeats 0
namespace A154258.MaximumCommonPrime.Positive
open A154258.MaximumCommonPrime A154258.ShiftDifference A154258.CommonPattern
def PositiveOff (v : ℕ) : Prop := ∃ s t, (2≤s ∧ 2≤t) ∧ shift s t=v
theorem unfiltered_rectangle {x d K B : ℕ} (positive : 0<d) (hK : 6≤K)
    (hB : B<Nat.fib (K-3)) (cover : 6*d≤B)
    (allRows : ∀ h : Fin 7, PositiveOff (x+h.val*d)) :
    ∀ h : Fin 7, ∃ s t, (2≤s ∧ 2≤t ∧ s≤2*K ∧ t≤K) ∧ shift s t=x+h.val*d := by
  classical
  choose s t ok eq using (show ∀ h : Fin 7, ∃ i j, (2≤i ∧ 2≤j) ∧ shift i j=x+h.val*d from allRows)
  obtain ⟨r,_,rm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  obtain ⟨c,_,cm⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have v (h : Fin 7) : value s t h=x+h.val*d := eq h
  have close (i j : Fin 7) : value s t i≤value s t j+B := by
    rw [v i,v j]
    have top := Nat.mul_le_mul_right d (show i.val≤6 by omega)
    omega
  have shape := joint_reduction s t r c K B hK hB (fun h => (ok h).1) (fun h => (ok h).2)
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
  · exact fun h => ⟨s h,t h,⟨(ok h).1,(ok h).2,(rect h).1,(rect h).2⟩,eq h⟩

#print axioms unfiltered_rectangle
end A154258.MaximumCommonPrime.Positive
