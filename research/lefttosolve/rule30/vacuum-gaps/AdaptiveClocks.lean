import PrefixClocks

/-! A prefix either keeps its period within a doubling factor, or contains two
period jumps whose markers have already settled by an explicit time. -/
namespace Rule30LeftClocks

theorem crossing (f : Nat → Nat) (k n b : Nat) (kn : k≤n)
    (start : f k≤b) (finish : b<f n) :
    ∃j, k≤j ∧ j<n ∧ f j≤b ∧ b<f (j+1) := by
  induction n with
  | zero =>
    have e : k=0 := by omega
    rw [e] at start
    omega
  | succ n ih =>
    have ne : k≠n+1 := by
      intro e
      rw [e] at start
      omega
    by_cases small : f n≤b
    · exact ⟨n,by omega,by omega,small,finish⟩
    · obtain ⟨j,lo,hi,old,next⟩ := ih (by omega) (by omega)
      exact ⟨j,lo,by omega,old,next⟩

private theorem grows {v : Nat → Nat → Bool} {i : Nat} :
    clock v (i+1)≤2*clock v i := by
  by_cases e : EventuallyPeriodic (v (i+1)) (clock v i)
  · rw [clock_keep e]; omega
  · rw [clock_jump e]; omega

theorem two_crossings (v : Nat → Nat → Bool) (k n : Nat) (le : k≤n) :
    clock v n≤2*clock v k ∨
    ∃i j, k≤i ∧ i<j ∧ j<n ∧
      (¬ EventuallyPeriodic (v (i+1)) (clock v i)) ∧
      (¬ EventuallyPeriodic (v (j+1)) (clock v j)) ∧ clock v (j+2)≤8*clock v k := by
  by_cases easy : clock v n≤2*clock v k
  · exact Or.inl easy
  apply Or.inr
  obtain ⟨j,kj,jn,sj,nj⟩ := crossing (clock v) k n (2*clock v k) le (by omega) (by omega)
  have jumpj : ¬ EventuallyPeriodic (v (j+1)) (clock v j) := by
    intro e
    rw [clock_keep e] at nj
    omega
  have ej := clock_jump jumpj
  obtain ⟨i,ki,ij,si,ni⟩ := crossing (clock v) k j (clock v k) kj (Nat.le_refl _) (by omega)
  have jumpi : ¬ EventuallyPeriodic (v (i+1)) (clock v i) := by
    intro e
    rw [clock_keep e] at ni
    omega
  have b : clock v (j+2)≤2*clock v (j+1) := grows (v:=v) (i:=j+1)
  exact ⟨i,j,ki,ij,jn,jumpi,jumpj,by omega⟩

end Rule30LeftClocks
#print axioms Rule30LeftClocks.crossing
#print axioms Rule30LeftClocks.two_crossings
