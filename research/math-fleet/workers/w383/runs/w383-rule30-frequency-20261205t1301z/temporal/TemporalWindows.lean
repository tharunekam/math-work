import Mathlib

namespace Rule30Temporal
open Finset

def shift (f : ℕ → ℤ) (n h : ℕ) : ℤ := ∑ t ∈ range n, f (t+h)

def window (f : ℕ → ℤ) (h t : ℕ) : ℤ := ∑ j ∈ range h, f (t+j)

def windowSum (f : ℕ → ℤ) (n h : ℕ) : ℤ := ∑ t ∈ range n, window f h t

def cross (f : ℕ → ℤ) (n i j : ℕ) : ℤ := ∑ t ∈ range n, f (t+i)*f (t+j)

def pairSum (f : ℕ → ℤ) (n h : ℕ) : ℤ := ∑ i ∈ range h, ∑ j ∈ range h, cross f n i j

theorem shift_step (f : ℕ → ℤ) (n h : ℕ) :
    shift f n (h+1) - shift f n h = f (n+h) - f h := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    simp only [shift, sum_range_succ] at ih ⊢
    rw [show n + (h+1) = n+1+h by omega]
    omega

/-- The contribution of both time endpoints in translating an interval by h sites. -/
theorem shift_error (f : ℕ → ℤ) (unit : ∀ t, |f t| ≤ 1) (n h : ℕ) :
    |shift f n h-shift f n 0| ≤ 2*(h:ℤ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step := shift_step f n h
    have bound : |f (n+h)-f h| ≤ 2 := by
      calc
        _ = |f (n+h) + -f h| := by rw [sub_eq_add_neg]
        _ ≤ |f (n+h)| + |-f h| := abs_add_le ..
        _ ≤ 2 := by rw [abs_neg]; have a:=unit (n+h); have b:=unit h; omega
    calc
      _ = |(shift f n (h+1)-shift f n h)+(shift f n h-shift f n 0)| := by congr 1; ring
      _ ≤ |shift f n (h+1)-shift f n h| + |shift f n h-shift f n 0| := abs_add_le ..
      _ ≤ _ := by rw [step]; push_cast; omega

theorem window_sum_swap (f : ℕ → ℤ) (n h : ℕ) :
    windowSum f n h = ∑ j ∈ range h, shift f n j := by
  unfold windowSum window shift
  exact Finset.sum_comm

/-- A finite bound on the discrepancy introduced by averaging forward windows. -/
theorem window_boundary (f : ℕ → ℤ) (unit : ∀ t, |f t| ≤ 1) (n h : ℕ) :
    |windowSum f n h-(h:ℤ)*shift f n 0| ≤ 2*(h:ℤ)*(h:ℤ) := by
  rw [window_sum_swap]
  let g (j : ℕ) := shift f n j - shift f n 0
  have lo (j : ℕ) (hj : j ∈ range h) : -(2*(h:ℤ)) ≤ g j := by
    have e := (abs_le.mp (shift_error f unit n j)).1
    have hj' := mem_range.mp hj
    dsimp [g]; omega
  have hi (j : ℕ) (hj : j ∈ range h) : g j ≤ 2*(h:ℤ) := by
    have e := (abs_le.mp (shift_error f unit n j)).2
    have hj' := mem_range.mp hj
    dsimp [g]; omega
  have a := Finset.sum_le_sum lo
  have b := Finset.sum_le_sum hi
  simp only [g,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a b
  apply abs_le.mpr
  constructor
  · calc
      _ = (h:ℤ)* -(2*(h:ℤ)) := by ring
      _ ≤ _ := a
  · calc
      _ ≤ (h:ℤ)*(2*(h:ℤ)) := b
      _ = _ := by ring

/-- The mean square of the sliding-window sums is exactly the sum of two-time correlations. -/
theorem window_energy (f : ℕ → ℤ) (n h : ℕ) :
    (∑ t ∈ range n, (window f h t)^2) = pairSum f n h := by
  unfold window pairSum cross
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i ∈ range h, ∑ t ∈ range n, ∑ j ∈ range h, f (t+i)*f (t+j) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Finite van der Corput inequality written with both protected endpoints. -/
theorem window_cauchy (f : ℕ → ℤ) (n h : ℕ) :
    (windowSum f n h)^2 ≤ (n:ℤ)*pairSum f n h := by
  have c := Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℤ)) (window f h)
  simpa only [windowSum,one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_one,window_energy] using c

end Rule30Temporal

#print axioms Rule30Temporal.shift_step
#print axioms Rule30Temporal.shift_error
#print axioms Rule30Temporal.window_sum_swap
#print axioms Rule30Temporal.window_boundary
#print axioms Rule30Temporal.window_energy
#print axioms Rule30Temporal.window_cauchy
