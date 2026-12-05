module
public import Init
public import ZeroRank

@[expose] public section
namespace A154258.Gaps

/-- Choose the first element of a given residue in any sufficiently long
interval. The returned phase index is relative to the least representative. -/
theorem full_phase_run {m r : Nat} (hm : 0 < m) (hr : r < m)
    (a L : Nat) : ∃ j, ∀ i < L, a ≤ r + m*(j+i) ∧ r + m*(j+i) < a + m*L := by
  let j := if a % m ≤ r then a / m else a / m + 1
  have div := Nat.mod_add_div a m
  have modlt := Nat.mod_lt a hm
  have first : a ≤ r + m*j ∧ r + m*j < a + m := by
    by_cases h : a % m ≤ r
    · simp only [j,if_pos h]
      omega
    · simp only [j,if_neg h,Nat.mul_add,Nat.mul_one]
      omega
  refine ⟨j,?_⟩
  intro i hi
  have prod := Nat.mul_le_mul_left m (show i+1 ≤ L by omega)
  rw [Nat.mul_add,Nat.mul_one] at prod
  rw [Nat.mul_add]
  omega

/-- Transfer two phase-coordinate escape bounds into an ordinary translated
rectangle. The index intervals may have different origins. -/
theorem rectangle_from_phase {m r s W H : Nat} (hm : 0 < m) (hr : r < m) (hs : s < m)
    (P : Nat → Nat → Prop)
    (phase : ∀ a b, ∃ i < W, ∃ j < H, P (r+m*(a+i)) (s+m*(b+j)))
    (a b : Nat) :
    ∃ x, a ≤ x ∧ x < a+m*W ∧ ∃ y, b ≤ y ∧ y < b+m*H ∧ P x y := by
  obtain ⟨q,hq⟩ := full_phase_run hm hr a W
  obtain ⟨v,hv⟩ := full_phase_run hm hs b H
  obtain ⟨i,hi,j,hj,good⟩ := phase q v
  exact ⟨_,(hq i hi).1,(hq i hi).2,_,(hv j hj).1,(hv j hj).2,good⟩

end A154258.Gaps
#print axioms A154258.Gaps.full_phase_run
#print axioms A154258.Gaps.rectangle_from_phase
