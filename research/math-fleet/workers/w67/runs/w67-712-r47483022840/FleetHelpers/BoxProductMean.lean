import Mathlib

namespace FleetHelpers.BoxProductMean
noncomputable section
structure Mean (α : Type*) where
  avg : (α → ℝ) → ℝ
  add : ∀ f g, avg (fun x => f x+g x) = avg f+avg g
  scale : ∀ (c : ℝ) f, avg (fun x => c*f x) = c*avg f
  one : avg (fun _ => 1) = 1
  mono : ∀ f g, (∀ i, f i ≤ g i) → avg f ≤ avg g

variable {α β γ : Type*}
def finite (I : Finset α) (w : α → ℝ) (hw : ∀ i∈I, 0 ≤ w i) (mass : ∑ i∈I,w i = 1) :
    Mean α where
  avg f := ∑ i∈I,w i*f i
  add f g := by simp only [mul_add,Finset.sum_add_distrib]
  scale c f := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  one := by simpa only [mul_one] using mass
  mono f g h := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i) (hw i hi)

def prod (A : Mean α) (B : Mean β) : Mean (α × β) where
  avg f := A.avg fun a => B.avg fun b => f (a,b)
  add f g := by simp only [B.add,A.add]
  scale c f := by simp only [B.scale,A.scale]
  one := by simp only [B.one,A.one]
  mono f g h := A.mono _ _ fun a => B.mono _ _ fun b => h (a,b)
theorem constant (M : Mean α) (c : ℝ) : M.avg (fun _ => c) = c := by
  simpa only [mul_one,M.one] using M.scale c (fun _ => 1)
theorem nonneg (M : Mean α) {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ M.avg f := by
  simpa only [constant] using M.mono (fun _ => 0) f hf
theorem affine (M : Mean α) (f : α → ℝ) (a b : ℝ) :
    M.avg (fun i => a+b*f i) = a+b*M.avg f := by rw [M.add,constant,M.scale]
theorem scale_right (M : Mean α) (f : α → ℝ) (c : ℝ) :
    M.avg (fun i => f i*c) = M.avg f*c := by simpa only [mul_comm] using M.scale c f
theorem support_pow (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ x^(n+1)-((n:ℝ)+1)*t^n*x+(n:ℝ)*t^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := mul_nonneg hx ih
    have b := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg ht n))
      (sq_nonneg (x-t))
    simp only [Nat.cast_succ,pow_succ] at a b ⊢
    nlinarith only [a,b]
theorem jensen (M : Mean α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    (M.avg f)^n ≤ M.avg (fun i => (f i)^n) := by
  cases n with
  | zero => simp only [pow_zero,M.one,le_refl]
  | succ n =>
    have h : ∀ i, -(n:ℝ)*(M.avg f)^(n+1)+(((n:ℝ)+1)*(M.avg f)^n)*f i ≤ (f i)^(n+1) := by
      intro i
      nlinarith only [support_pow (f i) (M.avg f) (hf i) (nonneg M hf) n]
    have H := M.mono _ _ h
    rw [affine] at H
    simp only [pow_succ] at H ⊢
    nlinarith only [H]
def Comm (A : Mean α) (B : Mean β) : Prop :=
  ∀ f : α → β → ℝ, A.avg (fun x => B.avg (f x)) = B.avg (fun y => A.avg fun x => f x y)
theorem finite_comm (I : Finset α) (w : α → ℝ) (hw : ∀ i∈I, 0 ≤ w i)
    (mass : ∑ i∈I,w i = 1) : Comm (finite I w hw mass) (finite I w hw mass) := by
  intro f
  change (∑ i∈I,w i*(∑ j∈I,w j*f i j)) = ∑ j∈I,w j*(∑ i∈I,w i*f i j)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
theorem prod_comm (A : Mean α) (B : Mean β) (C : Mean γ) (hAB : Comm A B) (hAC : Comm A C) :
    Comm A (prod B C) := by
  intro f
  change A.avg (fun x => B.avg fun y => C.avg fun z => f x (y,z)) =
    B.avg (fun y => C.avg fun z => A.avg fun x => f x (y,z))
  exact (hAB (fun x y => C.avg fun z => f x (y,z))).trans
    (congrArg B.avg (funext fun y => hAC (fun x z => f x (y,z))))
end
end FleetHelpers.BoxProductMean
