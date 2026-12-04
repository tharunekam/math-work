import Mathlib

noncomputable section
namespace WastlundQueueBinomialTranslation

abbrev Seq := ℕ → ℂ

def next (s : ℂ) (f : Seq) (j : ℕ) : ℂ := f (j+1)+s*f j

/-- The degree-d binomial translation of raw moments, evaluated by Horner shifts. -/
def tr (s : ℂ) : ℕ → Seq → ℂ
  | 0, f => f 0
  | d+1, f => tr s d (next s f)

theorem linear (s a b : ℂ) (d : ℕ) (f g : Seq) :
    tr s d (fun j => a*f j+b*g j) = a*tr s d f+b*tr s d g := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    have e : next s (fun j => a*f j+b*g j) =
        fun j => a*next s f j+b*next s g j := by funext j; simp [next]; ring
    simp only [tr,e,ih]

theorem locality (s : ℂ) (d : ℕ) (f g : Seq) (h : ∀ j ≤ d, f j=g j) :
    tr s d f=tr s d g := by
  induction d generalizing f g with
  | zero => exact h 0 le_rfl
  | succ d ih =>
    apply ih
    intro j hj
    simp only [next,h (j+1) (by omega),h j (by omega)]

theorem combine (s t : ℂ) (d : ℕ) (f : Seq) :
    tr s d (fun j => tr t j f) = tr (s+t) d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    have e : next s (fun j => tr t j f) = fun j => tr t j (next (s+t) f) := by
      funext j
      have h := linear t 1 s j (next t f) f
      have hc : (fun l => 1*next t f l+s*f l) = next (s+t) f := by
        funext l; simp [next]; ring
      rw [hc,one_mul] at h
      exact h.symm
    simp only [tr,e,ih]

theorem unshifted (d : ℕ) (f : Seq) : tr 0 d f=f d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp [tr,ih,next]

def lower (f : Seq) (l : ℕ) : ℂ := (l:ℂ)*f (l-1)

theorem lower_succ (s : ℂ) (d : ℕ) (f : Seq) :
    tr s (d+1) (lower f)=((d:ℂ)+1)*tr s d f := by
  have comm (g : Seq) : next s (lower g) = fun j => 1*lower (next s g) j+1*g j := by
    funext j
    cases j with
    | zero => simp [next,lower]
    | succ j => simp [next,lower]; ring
  induction d generalizing f with
  | zero => simp [tr, next,lower]
  | succ d ih =>
    rw [tr,comm,linear,ih]
    simp only [one_mul,Nat.cast_add,Nat.cast_one,tr]
    ring

theorem index_succ (s : ℂ) (d : ℕ) (f : Seq) :
    tr s (d+1) (fun j => (j:ℂ)*f j) =
      ((d:ℂ)+1)*(tr s (d+1) f-s*tr s d f) := by
  let e : Seq := fun j => f (j+1)
  have he : (fun j : ℕ => (j:ℂ)*f j)=lower e := by
    funext j
    cases j <;> simp [lower,e]
  have hl := linear s 1 s d e f
  have ha : (fun j => 1*e j+s*f j)=next s f := by funext j; simp [e,next]
  rw [ha,one_mul] at hl
  rw [he,lower_succ,tr]
  linear_combination -((d:ℂ)+1)*hl

theorem norm_bound (s : ℂ) (d : ℕ) (f : Seq) (B C : ℝ) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h : ∀ j ≤ d, ‖f j‖ ≤ C*B^j) :
    ‖tr s d f‖ ≤ C*(B+‖s‖)^d := by
  induction d generalizing f C with
  | zero => simpa [tr] using h 0 le_rfl
  | succ d ih =>
    have plus : 0 ≤ B+‖s‖ := add_nonneg hB (norm_nonneg _)
    have hs (j : ℕ) (hj : j ≤ d) : ‖next s f j‖ ≤ (C*(B+‖s‖))*B^j := by
      calc
        _ ≤ ‖f (j+1)‖+‖s*f j‖ := norm_add_le _ _
        _ ≤ C*B^(j+1)+‖s‖*(C*B^j) := by
          rw [norm_mul]
          exact add_le_add (h _ (by omega)) (mul_le_mul_of_nonneg_left (h _ (by omega)) (norm_nonneg _))
        _ = _ := by rw [pow_succ]; ring
    calc
      _ ≤ (C*(B+‖s‖))*(B+‖s‖)^d := ih (next s f) _ (mul_nonneg hC plus) hs
      _ = _ := by rw [pow_succ]; ring

end WastlundQueueBinomialTranslation
