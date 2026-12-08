module

public import PrimeCirculantPower

@[expose] public section

namespace Erdos552.PrimeOrder

open scoped BigOperators

variable {p : ℕ} [prime : Fact p.Prime]

/-- Translation through t on the coordinates indexed by the field of p elements. -/
def shiftMatrix (t : ZMod p) : Matrix (ZMod p) (ZMod p) (ZMod p) :=
  fun i j => if i=j+t then 1 else 0

theorem shiftMatrix_zero : shiftMatrix (0 : ZMod p)=1 := by
  ext i j
  by_cases e : i=j <;> simp [shiftMatrix,Matrix.one_apply,e]

theorem shiftMatrix_add (s t : ZMod p) : shiftMatrix s*shiftMatrix t=shiftMatrix (s+t) := by
  ext i j
  change (∑ v, (if i=v+s then (1:ZMod p) else 0)*(if v=j+t then 1 else 0))=_
  rw [Finset.sum_eq_single (j+t)]
  · simp [shiftMatrix,add_comm,add_left_comm]
  · intro v _ ne; simp [ne]
  · simp

theorem shiftMatrix_power (a : ℕ) : (shiftMatrix (1 : ZMod p))^a=shiftMatrix (a : ZMod p) := by
  induction a with
  | zero => rw [pow_zero,Nat.cast_zero,shiftMatrix_zero]
  | succ a ih => rw [pow_succ,ih,shiftMatrix_add,Nat.cast_succ]

/-- A matrix invariant under simultaneous translation is a polynomial
in the shift. Its p-th power is its column sum times the identity. -/
theorem shift_invariant_power (M : Matrix (ZMod p) (ZMod p) (ZMod p))
    (cyclic : ∀ x y t,M (x+t) (y+t)=M x y) :
    M^p=(∑ t,M t 0) • (1 : Matrix (ZMod p) (ZMod p) (ZMod p)) := by
  classical
  have expand : M=∑ t : ZMod p,M t 0 • shiftMatrix t := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single (i-j)]
    · have value := cyclic i j (-j)
      simpa [shiftMatrix,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using value.symm
    · intro t _ ne
      have neq : i≠j+t := by
        intro e
        apply ne
        rw [e]
        abel
      simp [shiftMatrix,neq]
    · simp
  have order : (shiftMatrix (1 : ZMod p))^p=1 := by rw [shiftMatrix_power,ZMod.natCast_self,shiftMatrix_zero]
  have h := cyclic_polynomial_power (shiftMatrix (1 : ZMod p)) order (fun t : ZMod p => M t 0)
    (fun t => t.val) Finset.univ
  simp only [shiftMatrix_power,ZMod.natCast_zmod_val] at h
  rwa [←expand] at h

#print axioms shift_invariant_power

end Erdos552.PrimeOrder
