import Std

namespace EricksonOrderedSums

/-- Moving only the final anchor one unit to the right gives the even totals.
Every integer between the endpoint sums is attained by a distinct pair. -/
theorem interval_anchors {n extra : Nat} (hn : 3 ≤ n) (he : extra ≤ 1) :
    let x := fun i : Nat => if i = n then n+extra else i
    (∀ i j, i<j → j≤n → x i < x j) ∧
    (∀ i j, i<j → j≤n → 1 ≤ x i + x j ∧ x i + x j ≤ 2*n-1+extra) ∧
    (∀ s, 1 ≤ s → s ≤ 2*n-1+extra →
      ∃ i j : Nat, i<j ∧ j≤n ∧ x i+x j=s) := by
  let x := fun i : Nat => if i=n then n+extra else i
  change (∀ i j, i<j → j≤n → x i < x j) ∧
    (∀ i j, i<j → j≤n → 1 ≤ x i + x j ∧ x i + x j ≤ 2*n-1+extra) ∧
    (∀ s, 1 ≤ s → s ≤ 2*n-1+extra → ∃ i j : Nat, i<j ∧ j≤n ∧ x i+x j=s)
  have before {i : Nat} (h : i<n) : x i=i := by simp [x, Nat.ne_of_lt h]
  have last : x n=n+extra := by simp [x]
  have bounds {j : Nat} (hj : j≤n) : j ≤ x j ∧ x j ≤ n+extra := by
    by_cases eq : j=n
    · subst j; rw [last]; omega
    · rw [before (by omega)]; omega
  constructor
  · intro i j lt top
    rw [before (by omega)]
    exact Nat.lt_of_lt_of_le lt (bounds top).1
  constructor
  · intro i j lt top
    rw [before (by omega)]
    have := bounds top
    omega
  · intro s lo hi
    by_cases small : s<n
    · refine ⟨0,s,by omega,by omega,?_⟩
      rw [before (by omega : 0<n),before small,Nat.zero_add]
    by_cases eq : s=n
    · subst s
      refine ⟨1,n-1,by omega,by omega,?_⟩
      rw [before (by omega : 1<n),before (by omega : n-1<n)]
      omega
    refine ⟨s-(n+extra),n,by omega,Nat.le_refl _,?_⟩
    rw [before (by omega : s-(n+extra)<n),last]
    omega

/-- Every palette of at least five colors occurs as the exact ordered
pair sums of a strictly increasing list of at most k anchors. -/
theorem realize (k : Nat) (hk : 5 ≤ k) :
    ∃ n : Nat, 3≤n ∧ n+1≤k ∧ ∃ x : Nat → Nat,
      (∀ i j, i<j → j≤n → x i < x j) ∧
      (∀ i j, i<j → j≤n → 1 ≤ x i+x j ∧ x i+x j ≤ k) ∧
      (∀ s, 1≤s → s≤k → ∃ i j : Nat, i<j ∧ j≤n ∧ x i+x j=s) := by
  let n := (k+1)/2
  let extra := (k+1)%2
  have hn : 3≤n := by dsimp [n]; omega
  have he : extra≤1 := by dsimp [extra]; omega
  have top : 2*n-1+extra=k := by dsimp [n,extra]; omega
  refine ⟨n,hn,by dsimp [n]; omega,fun i => if i=n then n+extra else i,?_⟩
  simpa only [top] using interval_anchors hn he

/-- Four ordered points produce five different pair sums. -/
theorem five_of_four {a b c d : Nat} (ab : a<b) (bc : b<c) (cd : c<d) :
    a+b < a+c ∧ a+c < a+d ∧ a+d < b+d ∧ b+d < c+d := by omega

/-- All three pair sums on a triangle are different. -/
theorem three_of_three {a b c : Nat} (ab : a<b) (bc : b<c) :
    a+b < a+c ∧ a+c < b+c := by omega

end EricksonOrderedSums
