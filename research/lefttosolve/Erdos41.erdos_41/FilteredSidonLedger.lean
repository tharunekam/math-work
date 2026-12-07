module
prelude
public import IntegerHistogram
public import Init.Data.List.Lemmas
public import Init.Grind
public import Init.Grind.Ordered.Int
public import Init.GrindInstances.Ring.Int
public import Init.Omega

@[expose] public section
namespace Erdos41.FilteredSidonLedger
open IntegerHistogram

def mass (b : List Int) := total id b
def energy (b : List Int) := total (fun x : Int => x^2) b
def count (b : List Int) := total (fun _ : Int => 1) b

private theorem add_total {α : Type} (a b : α → Int) (rows : List α) :
    total (fun x => a x+b x) rows=total a rows+total b rows := by
  induction rows with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; omega

private theorem shell_sum {α : Type} (rows : List α) (bins : α → List Int)
    (w : α → Int) (Q : Int) (positive : ∀ i ∈ rows, 0≤w i)
    (multiple : ∀ i ∈ rows, w i*count (bins i)=Q) :
    total (fun i => w i*(mass (bins i))^2) rows ≤ Q*total (fun i => energy (bins i)) rows := by
  induction rows with
  | nil => simp [total]
  | cons i is ih =>
    have s : (mass (bins i))^2 ≤ count (bins i)*energy (bins i) :=
      finite_cauchy id (bins i)
    have h := Int.mul_le_mul_of_nonneg_left s (positive i (by simp))
    rw [←Int.mul_assoc,multiple i (by simp)] at h
    have rest := ih (fun j hj => positive j (by simp [hj])) (fun j hj => multiple j (by simp [hj]))
    simp only [total, Int.mul_add]
    omega

/-- A denominator-free histogram bound across an arbitrary finite selection
of shell levels. The capacity counts proper ordered differences only. -/
theorem capacity {α : Type} (rows : List α) (bins : α → List Int)
    (w : α → Int) (Q K : Int) (nonnegQ : 0≤Q) (wpos : ∀ i ∈ rows, 0≤w i)
    (div : ∀ i ∈ rows, w i*count (bins i)=Q)
    (available : total (fun i => energy (bins i)-mass (bins i)) rows ≤ K) :
    total (fun i => w i*(mass (bins i))^2) rows ≤ Q*(K+total (fun i => mass (bins i)) rows) := by
  have add := add_total (fun i => energy (bins i)-mass (bins i)) (fun i => mass (bins i)) rows
  simp only [Int.sub_add_cancel] at add
  have capped : total (fun i => energy (bins i)) rows ≤ K+total (fun i => mass (bins i)) rows := by omega
  exact Int.le_trans (shell_sum rows bins w Q wpos div) (Int.mul_le_mul_of_nonneg_left capped nonnegQ)

end Erdos41.FilteredSidonLedger
