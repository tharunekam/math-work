import Rule30FirstFrontHit

/-! Pigeonhole and finite propagation give aligned repetitions of every fixed finite observation shape. -/

namespace W51.TwoFronts

/-- Fix a spatial radius B, duration H, earliest age N and desired lag
divisor p. Two of the first 2^(2*(B+H)+1)+1 aligned starts have identical
whole observations. Thus no bounded spatial and temporal test can find
a discrepancy for all lags, even with the true singleton ancestry. -/
theorem aligned_finite_recurrence (B H N p : ℕ) (hp : 0 < p) :
    ∃ a b : ℕ, a < b ∧ b ≤ 2^(2*(B+H)+1) ∧
    N+p*a < N+p*b ∧
    ∀ t ≤ H, ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B →
      Rule30.state ((N+p*a)+t) i = Rule30.state ((N+p*b)+t) i := by
  classical
  let R := B+H
  let width := 2*R+1
  let f (j : Fin (2^width+1)) (v : Fin width) :=
    Rule30.state (N+p*j.val) ((v.val : ℤ) - (R : ℤ))
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have ordered : ∃ i j : Fin (2^width+1), i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i,j,h,same⟩
    · exact ⟨j,i,h,same.symm⟩
  obtain ⟨a,b,hab,eqrow⟩ := ordered
  have ha : a.val < b.val := hab
  have hb : b.val ≤ 2^(2*(B+H)+1) := by
    have bound := b.isLt
    change b.val < 2^(2*(B+H)+1)+1 at bound
    omega
  have age_lt := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ha hp) N
  refine ⟨a.val,b.val,ha,hb,age_lt,?_⟩
  intro t ht x low high
  apply full_interval _ _ t x
  intro y hy hy'
  have lo : -(R : ℤ) ≤ y := by dsimp [R]; omega
  have hi : y ≤ (R : ℤ) := by dsimp [R]; omega
  let v : Fin width := ⟨(y+(R : ℤ)).toNat, by dsimp [width]; omega⟩
  have ev := congrFun eqrow v
  change Rule30.state (N+p*a.val) (((y+(R : ℤ)).toNat : ℤ) - (R : ℤ)) =
    Rule30.state (N+p*b.val) (((y+(R : ℤ)).toNat : ℤ) - (R : ℤ)) at ev
  have coordinate : ((y+(R : ℤ)).toNat : ℤ) - (R : ℤ) = y := by omega
  rwa [coordinate] at ev

end W51.TwoFronts
