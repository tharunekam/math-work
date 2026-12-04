import Mathlib

noncomputable section
open scoped BigOperators

namespace WastlundSaturatedPoleTelescope

/-- A potential for exactly one deficit relative to the maximum possible
pending count at stage s of a k-column saturated board. -/
def potential (k s : ℝ) : ℝ := (k-s)*(k-s-1)/s

def ratio (k a s : ℝ) : ℝ :=
  s*((1+a*(k-1))*s-k*(a+1))/((k-1)*(a+1)*(s-1)^2)

def defect (k a s : ℝ) : ℝ :=
  (k+a-s+1+(k-s))/(s-1)+(k-2)*s*(k-s)*(k+a-s)/((k-1)*(a+1)*(s-1)^2)

/-- The exact cancellation between one-deficit transfer and the negative
last-row residue. This is an identity in real parameters. -/
theorem local_balance (k a s : ℝ) (hk : 2 < k) (ha : 0 < a) (hs : 1 < s) :
    defect k a s + ratio k a s * potential k s - potential k (s-1) =
      (k+a-s+1)/(s-1) := by
  have hk' : k-1 ≠ 0 := by linarith
  have ha' : a+1 ≠ 0 := by linarith
  have hs' : s-1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  unfold defect ratio potential
  field_simp [hk',ha',hs',hs0] <;> ring

/-- Finite prefix transfer exactly accumulates the positive remainders. -/
theorem telescope (w g h f e : ℕ → ℝ) (hw : ∀ i, w (i+1)=w i*g i)
    (hc : ∀ i, h i+g i*f (i+1)-f i=e i) (n : ℕ) :
    (∑ i ∈ Finset.range n, w i*h i)+w n*f n =
      w 0*f 0+∑ i ∈ Finset.range n, w i*e i := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [hw n]
    have eq := congrArg (fun x : ℝ => w n*x) (hc n)
    have he : w n*h n+(w n*g n)*f (n+1)=w n*f n+w n*e n := by
      change w n*(h n+g n*f (n+1)-f n)=w n*e n at eq
      linear_combination eq
    linarith only [ih,he]

/-- Strict positivity of the actual signed transfer whenever the remainder
and all entering prefix weights are positive. -/
theorem net_positive (w g h f e : ℕ → ℝ) (hw : ∀ i, w (i+1)=w i*g i)
    (hc : ∀ i, h i+g i*f (i+1)-f i=e i) (n : ℕ) (hn : 0 < n)
    (w0 : w 0 = 1) (fn : f n = 0)
    (wp : ∀ i < n, 0 < w i) (ep : ∀ i < n, 0 < e i) :
    f 0 < ∑ i ∈ Finset.range n, w i*h i := by
  have hh := telescope w g h f e hw hc n
  rw [w0,fn,mul_zero,add_zero,one_mul] at hh
  have hp : 0 < ∑ i ∈ Finset.range n, w i*e i := by
    apply Finset.sum_pos' (fun i hi => (mul_pos (wp i (Finset.mem_range.mp hi))
      (ep i (Finset.mem_range.mp hi))).le)
    exact ⟨0,Finset.mem_range.mpr hn,mul_pos (wp 0 hn) (ep 0 hn)⟩
  linarith only [hp,hh]

end WastlundSaturatedPoleTelescope
