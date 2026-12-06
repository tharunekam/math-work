module
prelude
public import Init
public import MinimalBatchCatalogue

@[expose] public section
namespace Erdos41.BatchSuffixDominance
open MinimalBatchCatalogue
abbrev Entry := Int × Nat

def coefficients (xs : List Entry) := xs.map Prod.fst

/-- The second coordinate is the consecutive physical gap, with a zero
first gap permitted to put the first site at the base. -/
def evaluation (b : Int) : List Entry → Int
  | [] => 0
  | (c,g)::rest => c*(b+(g:Int))+evaluation (b+(g:Int)) rest

def increment : List Entry → Int
  | [] => 0
  | (c,g)::rest => (c+(coefficients rest).sum)*(g:Int)+increment rest

theorem abel (xs : List Entry) (b : Int) :
    evaluation b xs=(coefficients xs).sum*b+increment xs := by
  induction xs generalizing b with
  | nil => simp [coefficients,evaluation,increment]
  | cons a xs ih =>
    obtain ⟨c,g⟩ := a
    change c*(b+(g:Int))+evaluation (b+(g:Int)) xs=
      (c+(coefficients xs).sum)*b+((c+(coefficients xs).sum)*(g:Int)+increment xs)
    rw [ih]
    grind

private theorem strict_last (xs : List Entry) (c : Int) (g : Nat) (cp : 0<c) (gp : 0<g)
    (positive : allSuffixNonnegative (coefficients (xs++[(c,g)]))=true) :
    0<increment (xs++[(c,g)]) := by
  induction xs with
  | nil =>
    change 0<(c+0)*(g:Int)+0
    rw [Int.add_zero,Int.add_zero]
    exact Int.mul_pos cp (by omega)
  | cons a xs ih =>
    obtain ⟨d,h⟩ := a
    let rest := xs++[(c,g)]
    have cond : (decide (0≤d+(coefficients rest).sum) && allSuffixNonnegative (coefficients rest))=true := positive
    obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp cond
    have nonneg := Int.mul_nonneg (of_decide_eq_true here) (Int.natCast_nonneg h)
    have tail : 0<increment rest := ih later
    change 0<(d+(coefficients rest).sum)*(h:Int)+increment rest
    omega

private theorem old_sum (row : List Nat) (b : Nat) (upper : ∀x∈row,x≤b) :
    row.sum≤row.length*b := by
  induction row with
  | nil => simp
  | cons a rest ih =>
    have one := upper a (by simp)
    have tail := ih (fun x hx => upper x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- If all positive triple slots contain new sites, the net signed
multiplicity is the number of old slots on the negative side. The positive
last gap and all nonnegative suffix sums rule out an equality of sums. -/
theorem excludes (b : Nat) (pre : List Entry) (c : Int) (g : Nat) (cp : 0<c) (gp : 0<g)
    (old : List Nat) (upper : ∀a∈old,a≤b)
    (mass : (coefficients (pre++[(c,g)])).sum=(old.length:Int))
    (positive : allSuffixNonnegative (coefficients (pre++[(c,g)]))=true) :
    (old.sum:Int)<evaluation (b:Int) (pre++[(c,g)]) := by
  have base := old_sum old b upper
  have base' : (old.sum:Int)≤(old.length:Int)*(b:Int) := Int.ofNat_le.mpr base
  have gain := strict_last pre c g cp gp positive
  rw [abel,mass]
  omega

end Erdos41.BatchSuffixDominance
#print axioms Erdos41.BatchSuffixDominance.abel
#print axioms Erdos41.BatchSuffixDominance.excludes
