import OneSidedPath
import Mathlib.Algebra.BigOperators.Ring.List

namespace IndependentCoins489584.OneSided

/-- Descending ordinary exponents of the selected sign, excluding the terminal. -/
def exponents (neg : Bool) : List Digit → List ℕ
  | [] => []
  | z::zs => (exponents neg zs).map Nat.succ ++ if use neg z=1 then [0] else []

@[simp] theorem use_pos : use false=Digit.p := by funext z; rfl
@[simp] theorem use_neg : use true=Digit.n := by funext z; rfl

theorem use_le (o : Bool) (z : Digit) : use o z≤1 := by cases o <;> cases z <;> decide

theorem length_exponents (o : Bool) (ds : List Digit) :
    (exponents o ds).length=tally (use o) ds := by
  induction ds with
  | nil => rfl
  | cons z ds ih =>
    have hu := use_le o z
    by_cases one : use o z=1 <;> simp [exponents,tally,one,ih] <;> omega

theorem exp_mem_zero (o : Bool) (z : Digit) (ds : List Digit) :
    0∈exponents o (z::ds) ↔ use o z=1 := by
  by_cases h : use o z=1 <;> simp [exponents,h]

theorem exp_mem_succ (o : Bool) (z : Digit) (ds : List Digit) (e : ℕ) :
    e+1∈exponents o (z::ds) ↔ e∈exponents o ds := by
  by_cases h : use o z=1 <;> simp [exponents,h]

theorem exponents_fit {o ds e} (h : e∈exponents o ds) : e<ds.length := by
  induction ds generalizing e with
  | nil => simp [exponents] at h
  | cons z ds ih =>
    cases e with
    | zero => simp
    | succ e => exact Nat.succ_lt_succ (ih ((exp_mem_succ o z ds e).mp h))

theorem exponent_disjoint (ds : List Digit) : ∀ e∈exponents false ds, e∉exponents true ds := by
  induction ds with
  | nil => simp [exponents]
  | cons z ds ih =>
    intro e hp hn
    cases e with
    | zero =>
      have p := (exp_mem_zero false z ds).mp hp
      have n := (exp_mem_zero true z ds).mp hn
      cases z <;> simp [use,Digit.p,Digit.n] at *
    | succ e => exact ih e ((exp_mem_succ false z ds e).mp hp) ((exp_mem_succ true z ds e).mp hn)

theorem exponents_descending (o : Bool) (ds : List Digit) :
    (exponents o ds).Pairwise (· > ·) := by
  induction ds with
  | nil => simp [exponents]
  | cons z ds ih =>
    have mapped : ((exponents o ds).map Nat.succ).Pairwise (· > ·) :=
      List.pairwise_map.mpr (ih.imp (fun h => Nat.succ_lt_succ h))
    by_cases h : use o z=1
    · simp only [exponents,h,if_true,List.pairwise_append,List.pairwise_singleton,true_and]
      exact ⟨mapped,by
        intro x hx y hy
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        simp only [List.mem_singleton] at hy
        omega⟩
    · simpa [exponents,h] using mapped

def maskValue (xs : List ℕ) := (xs.map (fun e => (2:ℕ)^e)).sum

private theorem shift_value (xs : List ℕ) : maskValue (xs.map Nat.succ)=2*maskValue xs := by
  induction xs with
  | nil => simp [maskValue]
  | cons x xs ih =>
    change (2:ℕ)^(x+1)+maskValue (xs.map Nat.succ)=2*(2^x+maskValue xs)
    rw [ih,pow_succ]; ring

theorem exponents_value (o : Bool) (ds : List Digit) :
    maskValue (exponents o ds)=WordValue (use o) ds := by
  induction ds with
  | nil => rfl
  | cons z ds ih =>
    have law := shift_value (exponents o ds)
    by_cases h : use o z=1
    · simp only [exponents,h,if_true,WordValue]
      change (List.map (fun e => (2:ℕ)^e) (_++[0])).sum=_
      rw [List.map_append,List.sum_append]
      change maskValue ((exponents o ds).map Nat.succ)+1=_
      rw [law,ih]; omega
    · have u := use_le o z
      simp only [exponents,h,if_false,List.append_nil,WordValue]
      rw [law,ih]; omega

theorem paid_at_or_above (o : Bool) (ds : List Digit) (e : ℕ) :
    ((exponents o ds).filter (fun k => decide (e≤k))).length=tally (use o) (ds.drop e) := by
  induction ds generalizing e with
  | nil => simp [exponents,tally]
  | cons z ds ih =>
    cases e with
    | zero => simpa using length_exponents o (z::ds)
    | succ e =>
      by_cases h : use o z=1 <;>
        simpa [exponents,h,List.filter_map,Function.comp_def] using ih e

theorem prefix_expense {m o top ds} (e : ℕ)
    (bound : expense m o top (ds.drop e)≤capacity (ds.length-e)) :
    ((exponents o ds).filter (fun k => decide (e≤k))).length +
        (if o then 0 else topPrice m top) ≤ capacity (ds.length-e) := by
  rw [paid_at_or_above]
  cases o <;> simpa [expense] using bound

end IndependentCoins489584.OneSided

#print axioms IndependentCoins489584.OneSided.exponents_value
#print axioms IndependentCoins489584.OneSided.paid_at_or_above
