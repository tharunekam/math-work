prelude
import SidonGapCount
import Init.Data.List.Lemmas
import Init.Data.List.Erase

namespace Erdos39.GapWeightBudget

private def positives : Nat → List Nat
  | 0 => []
  | n+1 => (n+1) :: positives n

private theorem mem_positives (d n : Nat) : d ∈ positives n ↔ 0<d ∧ d≤n := by
  induction n with
  | zero => simp [positives] <;> omega
  | succ n ih =>
    rw [positives,List.mem_cons,ih]
    omega

private theorem positives_length (n : Nat) : (positives n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [positives,ih]

def weight (r : Nat) (ds : List Nat) := (ds.map (fun d => r-d)).sum

private theorem erase_sum (ys : List Nat) (w : Nat → Nat) (x : Nat) (hy : x∈ys) :
    w x+((ys.erase x).map w).sum=(ys.map w).sum := by
  induction ys with
  | nil => simp at hy
  | cons y ys ih =>
    by_cases eq : y=x
    · subst y
      simp
    · have tail : x∈ys := (List.mem_cons.mp hy).resolve_left (Ne.symm eq)
      have step := ih tail
      simp [eq] <;> omega

private theorem sum_subset (xs ys : List Nat) (w : Nat → Nat) (nd : xs.Nodup)
    (sub : xs ⊆ ys) : (xs.map w).sum≤(ys.map w).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨notmem,tailnd⟩ := List.nodup_cons.mp nd
    have member := sub List.mem_cons_self
    have tail : xs ⊆ ys.erase x := by
      intro y hy
      apply (List.mem_erase_of_ne _).mpr (sub (List.mem_cons_of_mem x hy))
      intro eq
      exact notmem (eq ▸ hy)
    have bound := ih (ys.erase x) tailnd tail
    have spent := erase_sum ys w x member
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem next_weight (r : Nat) (xs : List Nat) (hb : ∀ d∈xs, d≤r) :
    weight (r+1) xs=weight r xs+xs.length := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    have hd := hb d List.mem_cons_self
    have tail := ih (fun x hx => hb x (List.mem_cons_of_mem d hx))
    change (r+1-d)+weight (r+1) ds=(r-d+weight r ds)+(ds.length+1)
    omega

private theorem triangular (r : Nat) : 2*weight r (positives r)=r*(r-1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have step := next_weight r (positives r) (fun d h => ((mem_positives d r).mp h).2)
    rw [positives_length] at step
    change 2*((r+1-(r+1))+weight (r+1) (positives r))=(r+1)*(r+1-1)
    simp only [Nat.sub_self,Nat.zero_add,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
    cases r with
    | zero => rfl
    | succ r =>
      simp only [Nat.succ_sub_one,Nat.mul_succ] at ih ⊢
      omega

private theorem filter_weight (r : Nat) (ds : List Nat) :
    weight r (ds.filter (fun d => decide (d≤r))) = weight r ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d≤r
    · simp only [List.filter_cons,h,decide_true,if_true]
      exact congrArg (fun n => (r-d)+n) ih
    · simp only [List.filter_cons,h,decide_false,if_false,Bool.false_eq_true]
      change _=(r-d)+weight r ds
      rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_add,ih]

private theorem missing_weight (h : Nat) (ms : List Nat) (hb : ∀ d∈ms, d≤h) :
    h*ms.length≤weight (2*h) ms := by
  induction ms with
  | nil => simp [weight]
  | cons d ds ih =>
    have hd := hb d List.mem_cons_self
    have ht := ih (fun x hx => hb x (List.mem_cons_of_mem d hx))
    change h*(ds.length+1)≤(2*h-d)+weight (2*h) ds
    rw [Nat.mul_add,Nat.mul_one]
    omega

/-- Distinct occupied distances spend their triangular weights once. Each
unoccupied positive distance up to h leaves at least h unused weight. -/
theorem budget (h : Nat) (ds ms : List Nat) (hd : ds.Nodup) (hm : ms.Nodup)
    (pos : ∀ d∈ds, 0<d) (short : ∀ d∈ms, 0<d ∧ d≤h)
    (separate : ∀ d∈ms, d∉ds) :
    2*weight (2*h) ds+(2*h)*ms.length ≤ (2*h)*(2*h-1) := by
  let used := ds.filter (fun d => decide (d≤2*h))
  have nodup : (used++ms).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Nodup.sublist List.filter_sublist hd,hm,?_⟩
    intro x hx y hy eq
    exact separate y hy (eq ▸ (List.mem_filter.mp hx).1)
  have subset : used++ms ⊆ positives (2*h) := by
    intro d member
    apply (mem_positives _ _).mpr
    rcases List.mem_append.mp member with hu|hh
    · obtain ⟨inlist,hb⟩ := List.mem_filter.mp hu
      exact ⟨pos d inlist,of_decide_eq_true hb⟩
    · have := short d hh
      omega
  have total := sum_subset (used++ms) (positives (2*h)) (fun d => 2*h-d) nodup subset
  simp only [List.map_append,List.sum_append] at total
  change weight (2*h) used + weight (2*h) ms ≤ weight (2*h) _ at total
  have eq : weight (2*h) used=weight (2*h) ds := filter_weight _ _
  rw [eq] at total
  have lower := missing_weight h ms (fun d he => (short d he).2)
  have upper := triangular (2*h)
  rw [Nat.mul_assoc]
  omega

end Erdos39.GapWeightBudget
