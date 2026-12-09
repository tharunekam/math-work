import QueueBinomialTranslation
import QueueCenteredTerminal

noncomputable section
open scoped BigOperators

namespace WastlundQueueTerminalTranslation
open WastlundQueueBinomialTranslation

/-- Pascal's recursion summed against an arbitrary finite sequence. -/
theorem pascal_sum (d : ℕ) (f : Seq) :
    (∑ j ∈ Finset.range (d+1+1), ((d+1).choose j:ℂ)*f j) =
      ∑ j ∈ Finset.range (d+1), (d.choose j:ℂ)*(f j+f (j+1)) := by
  have hleft : (∑ j ∈ Finset.range (d+1), (d.choose (j+1):ℂ)*f (j+1))+f 0 =
      ∑ j ∈ Finset.range (d+1), (d.choose j:ℂ)*f j := by
    have h := Finset.sum_range_succ' (fun j => (d.choose j:ℂ)*f j) (d+1)
    rw [Finset.sum_range_succ] at h
    simpa only [Nat.choose_eq_zero_of_lt (by omega : d < d+1),Nat.cast_zero,zero_mul,add_zero,
      Nat.choose_zero_right,Nat.cast_one,one_mul] using h.symm
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_succ_succ',Nat.cast_add,add_mul,
    Finset.sum_add_distrib,mul_add]
  linear_combination hleft

theorem explicit (s : ℂ) (d : ℕ) (f : Seq) :
    tr s d f=∑ j ∈ Finset.range (d+1), (d.choose j:ℂ)*s^(d-j)*f j := by
  induction d generalizing f with
  | zero => simp [tr]
  | succ d ih =>
    rw [tr,ih]
    have h := pascal_sum d (fun j => s^(d+1-j)*f j)
    simp only [←mul_assoc] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ d := by simpa using Finset.mem_range.mp hj
    have e : d+1-j=(d-j)+1 := by omega
    simp only [next,e,pow_succ,Nat.add_sub_add_right]
    ring

def mark (w : ℂ) (d : ℕ) (f : Seq) : ℂ :=
  ∑ j ∈ Finset.range (d+1), (d.choose j:ℂ)*w^j*f j

theorem invert_mark (w : ℂ) (hw : w ≠ 0) (d : ℕ) (f : Seq) :
    mark w d f=w^d*tr w⁻¹ d f := by
  rw [mark,explicit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ d := by simpa using Finset.mem_range.mp hj
  have e : w^d*(w⁻¹)^(d-j)=w^j := by
    rw [inv_pow,←div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hw),←pow_add,Nat.add_sub_of_le hle]
  linear_combination -((d.choose j:ℂ)*f j)*e

/-- Exact finite binomial change of the marking variable at a moving center. -/
theorem recenter (w r : ℂ) (hw : w ≠ 0) (h : 1+w*r ≠ 0) (d : ℕ) (f : Seq) :
    mark w d f = (1+w*r)^d*mark (w/(1+w*r)) d (fun j => tr (-r) j f) := by
  rw [invert_mark w hw,invert_mark _ (div_ne_zero hw h),combine]
  have e : (w/(1+w*r))⁻¹ + -r=w⁻¹ := by
    field_simp
    <;> ring
  rw [e,←mul_assoc,←mul_pow]
  have e' : (1+w*r)*(w/(1+w*r))=w := by field_simp
  rw [e']

theorem nonzero_of_center (k : ℕ) (hk : 1 ≤ k) (w r : ℂ)
    (hw : w ≠ 0) (h : 1+w*r ≠ 0) (b : ℝ) (hb : 0 ≤ b) (f : Seq)
    (h0 : tr (-r) 0 f=1) (h1 : tr (-r) 1 f=0)
    (ht : ∀ j ≤ k, ‖tr (-r) j f‖ ≤ (j.factorial:ℝ)*b^j)
    (hs : (k:ℝ)*‖w/(1+w*r)‖*b ≤ 1/2) : mark w k f ≠ 0 := by
  rw [recenter w r hw h]
  exact mul_ne_zero (pow_ne_zero _ h)
    (WastlundQueueCenteredTerminal.binomial_nonzero k hk _ b hb _ h0 h1 ht hs)

end WastlundQueueTerminalTranslation
