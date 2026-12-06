import Init

/-! Finite lower certificates for the open-interval convention in Erdős 711(i).
The predicate is the body of `Erdos711.HasDivisibleDistinctTuple` at Formal
Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. -/
namespace Erdos711Finite

def HasTuple (n m L : Nat) : Prop :=
  ∃ a : Fin n → Nat, Function.Injective a ∧
    ∀ i : Fin n, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i

/-- Restrict a matching to the rows k, 2k, ..., nk and divide every value by k. -/
theorem descend {n m L k : Nat} (hk : 0 < k) :
    HasTuple (k * n) (k * m) (k * L) → HasTuple n m L := by
  rintro ⟨a, ha, hrow⟩
  let idx (i : Fin n) : Fin (k * n) :=
    ⟨k * (i.val + 1) - 1, by
      have h : k * (i.val + 1) ≤ k * n := Nat.mul_le_mul_left k (Nat.succ_le_of_lt i.isLt)
      have hp : 0 < k * (i.val + 1) := Nat.mul_pos hk (Nat.succ_pos i.val)
      omega⟩
  have index (i : Fin n) : (idx i).val + 1 = k * (i.val + 1) := by
    dsimp [idx]
    have hp : 0 < k * (i.val + 1) := Nat.mul_pos hk (Nat.succ_pos i.val)
    omega
  have divisible (i : Fin n) : k ∣ a (idx i) := by
    have h := (hrow (idx i)).2.2
    rw [index i] at h
    exact Nat.dvd_trans (Nat.dvd_mul_right k (i.val + 1)) h
  have recover (i : Fin n) : k * (a (idx i) / k) = a (idx i) := by
    rw [Nat.mul_comm, Nat.div_mul_cancel (divisible i)]
  refine ⟨fun i => a (idx i) / k, ?_, ?_⟩
  · intro i j hij
    have hval := congrArg (fun x : Nat => k * x) hij
    change k * (a (idx i) / k) = k * (a (idx j) / k) at hval
    rw [recover, recover] at hval
    have hi := congrArg (fun z : Fin (k * n) => z.val + 1) (ha hval)
    change (idx i).val + 1 = (idx j).val + 1 at hi
    rw [index, index] at hi
    have := Nat.eq_of_mul_eq_mul_left hk hi
    exact Fin.ext (by omega)
  · intro i
    obtain ⟨h₁,h₂,h₃⟩ := hrow (idx i)
    rw [← recover i] at h₁ h₂
    rw [← Nat.mul_add] at h₂
    refine ⟨Nat.lt_of_mul_lt_mul_left h₁, Nat.lt_of_mul_lt_mul_left h₂, ?_⟩
    rw [index i] at h₃
    obtain ⟨c,hc⟩ := h₃
    refine ⟨c, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [recover, hc, Nat.mul_assoc]

theorem dilate_obstruction {n m L k : Nat} (hk : 0 < k) (bad : ¬ HasTuple n m L) :
    ¬ HasTuple (k * n) (k * m) (k * L) := fun good => bad (descend hk good)

#print axioms descend
#print axioms dilate_obstruction
end Erdos711Finite
