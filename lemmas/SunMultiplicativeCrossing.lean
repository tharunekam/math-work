prelude
import Init.Grind
import Init.Classical
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow

namespace SunMultiplicative

private theorem growth (a b : Nat) (ha : b<a) (j : Nat) :
    (b+j)*b^j ≤ b*a^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have little : (b+(j+1))*b≤(b+j)*(b+1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
    have main := Nat.le_trans little (Nat.mul_le_mul_left (b+j) (by omega : b+1≤a))
    calc
      (b+(j+1))*b^(j+1) = ((b+(j+1))*b)*b^j := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((b+j)*a)*b^j := Nat.mul_le_mul_right _ main
      _ = ((b+j)*b^j)*a := by ac_rfl
      _ ≤ (b*a^j)*a := Nat.mul_le_mul_right a ih
      _ = b*a^(j+1) := by rw [Nat.pow_succ]; ac_rfl

private theorem crossing {P : Nat→Prop} [DecidablePred P] (initial : ¬P 0)
    {k : Nat} (hk : P k) : ∃ j, ¬P j ∧ P (j+1) := by
  induction k with
  | zero => exact False.elim (initial hk)
  | succ k ih =>
    by_cases h : P k
    · exact ih h
    · exact ⟨k,h,hk⟩

/-- Raising the ratio a/b through a threshold U/V returns a first crossing
with multiplicative overshoot strictly less than a/b. -/
theorem cross_ratio {a b U V : Nat} (hb : 0<b) (hba : b<a) (hv : 0<V) (hvu : V<U) :
    ∃ j, U*b^(j+1) ≤ V*a^(j+1) ∧ (V*a^(j+1))*b < (U*b^(j+1))*a := by
  let k := U*b
  have growth' := growth a b hba k
  have low : (U*b)*b^k ≤ (b+k)*b^k := Nat.mul_le_mul_right _ (by dsimp [k]; omega)
  have le : U*b^k ≤ a^k := Nat.le_of_mul_le_mul_left (by
    calc
      b*(U*b^k) = (U*b)*b^k := by ac_rfl
      _ ≤ b*a^k := Nat.le_trans low growth') hb
  have goal : U*b^k ≤ V*a^k := Nat.le_trans le (Nat.le_mul_of_pos_left _ hv)
  obtain ⟨j,prev,next⟩ := crossing (P:=fun j => U*b^j ≤ V*a^j) (by simp; omega) goal
  refine ⟨j,next,?_⟩
  have lt : V*a^j<U*b^j := Nat.lt_of_not_ge prev
  have scaled := Nat.mul_lt_mul_of_pos_right lt (Nat.mul_pos (Nat.lt_trans hb hba) hb)
  rw [Nat.pow_succ,Nat.pow_succ]
  calc
    V*(a^j*a)*b = (V*a^j)*(a*b) := by ac_rfl
    _ < (U*b^j)*(a*b) := scaled
    _ = U*(b^j*b)*a := by ac_rfl

/-- The finite first crossing transfers an arbitrarily accurate homogeneous
power comparison into the inhomogeneous ratio with leading coefficient 2.
Both exponents in the output are at least the corresponding input exponents. -/
theorem target_two {u v N : Nat} (hu : 0<u) (Npos : 0<N)
    (h₁ : N*3^u < (N+1)*5^v) (h₂ : N*5^v < (N+1)*3^u) :
    ∃ b k, u≤b ∧ v≤k ∧ N*(2*3^b)<(N+1)*5^k ∧ N*5^k<(N+1)*(2*3^b) := by
  have neq : 3^u ≠ 5^v := by
    intro eq
    have ha : 3^u%3=0 := by cases u with | zero => omega | succ u => simp [Nat.pow_succ]
    have h5 : ∀ k : Nat, 5^k%3=1 ∨ 5^k%3=2 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ,Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide
    have := h5 v
    omega
  have upper {x y b a : Nat} (near : N*a<(N+1)*b) (rel : x*b < y*a)
      (hy : 0<y) : N*x < (N+1)*y := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    calc
      N*x*b=N*(x*b) := Nat.mul_assoc ..
      _ < N*(y*a) := Nat.mul_lt_mul_of_pos_left rel Npos
      _ = y*(N*a) := by ac_rfl
      _ < y*((N+1)*b) := Nat.mul_lt_mul_of_pos_left near hy
      _ = (N+1)*y*b := by ac_rfl
  have lower {x y : Nat} (le : x≤y) (hy : 0<y) : N*x<(N+1)*y := by
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left N le) (by rw [Nat.add_mul]; simp; omega)
  by_cases h : 5^v<3^u
  · obtain ⟨j,lo,hi⟩ := cross_ratio (a:=3^u) (b:=5^v) (U:=5) (V:=2)
      (Nat.pow_pos (by decide)) h (by decide) (by decide)
    refine ⟨u*(j+1),v*(j+1)+1,?_,?_,?_,?_⟩
    · rw [Nat.mul_add]; simp
    · rw [Nat.mul_add]; simp; omega
    · rw [Nat.pow_succ, Nat.pow_mul,Nat.pow_mul, Nat.mul_comm ((5^v)^(j+1)) 5]
      exact upper h₁ hi (by exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide))))
    · rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_mul,Nat.mul_comm ((5^v)^(j+1)) 5]
      exact lower lo (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide))))
  · have hs : 3^u<5^v := by omega
    obtain ⟨j,lo,hi⟩ := cross_ratio (a:=5^v) (b:=3^u) (U:=2) (V:=1)
      (Nat.pow_pos (by decide)) hs (by decide) (by decide)
    simp only [Nat.one_mul] at lo hi
    refine ⟨u*(j+1),v*(j+1),?_,?_,?_,?_⟩
    · rw [Nat.mul_add]; simp
    · rw [Nat.mul_add]; simp
    · rw [Nat.pow_mul,Nat.pow_mul]; exact lower lo (Nat.pow_pos (Nat.pow_pos (by decide)))
    · rw [Nat.pow_mul,Nat.pow_mul]
      exact upper h₂ hi (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide))))

#print axioms cross_ratio
#print axioms target_two
end SunMultiplicative
