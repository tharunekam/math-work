import OrderBands

/-! An excluded degree at any order above its lower square gives an excluded degree in an exact band. -/
namespace Ramsey552.MissingTail

private theorem sqrt_lower {n a : Nat} (h : a^2≤n) : a≤n.sqrt := by
  by_cases enough : a≤n.sqrt
  · exact enough
  · have bound : n.sqrt.succ≤a := by omega
    have mul := Nat.mul_self_le_mul_self bound
    have upper := Nat.lt_succ_sqrt n
    simp only [Nat.pow_two] at h
    omega

/-- At the same order a missing degree moves upward to the scheduled even degree. -/
theorem localize (possible : Nat→Nat→Prop)
    (descend : ∀ n k j,k%2=0 → j%2=0 → k≤j → possible n j → possible n k)
    (n k c : Nat) (ev : k%2=0) (room : (k+c+1)^2≤n) (absent : ¬possible n k) :
    ∃ j, k≤j ∧ j%2=0 ∧ (j+c+1)^2≤n ∧ n<(j+c+3)^2 ∧ ¬possible n j := by
  have low := sqrt_lower room
  let j := scheduledDegree n.sqrt c
  have even : j%2=0 := by dsimp [j,scheduledDegree];omega
  have le : k≤j := by dsimp [j,scheduledDegree];omega
  have band := (scheduled_square_band (n:=n) (c:=c) (k:=j) (by omega) even).mp rfl
  exact ⟨j,le,even,band.1,band.2,fun hj => absent (descend n k j ev even le hj)⟩

/-- The unbounded obstruction needs only the lower square. No upper bound on the order is necessary. -/
theorem exact_tail (possible : Nat→Nat→Prop)
    (descend : ∀ n k j,k%2=0 → j%2=0 → k≤j → possible n j → possible n k) (c K : Nat) :
    (∃ k, K≤k ∧ k%2=0 ∧ ∃ n, (k+c+1)^2≤n ∧ n<(k+c+3)^2 ∧ ¬possible n k) ↔
    (∃ k, K≤k ∧ k%2=0 ∧ ∃ n, (k+c+1)^2≤n ∧ ¬possible n k) := by
  constructor
  · rintro ⟨k,large,even,n,lo,_,absent⟩; exact ⟨k,large,even,n,lo,absent⟩
  · rintro ⟨k,large,even,n,lo,absent⟩
    obtain ⟨j,le,je,jlo,jhi,jabs⟩ := localize possible descend n k c even lo absent
    exact ⟨j,Nat.le_trans large le,je,n,jlo,jhi,jabs⟩

#print axioms localize
#print axioms exact_tail
end Ramsey552.MissingTail
