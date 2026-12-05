import Init

/-! The four enumeration definitions and the certified force-index projection are from
JD Jones, EuclideanMidpointRigidity, commit 4929a3c843e8b8c2905581575d9d5644694e0c79
(MIT). The cardinality and cutoff results are new. -/
/-
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace EuclideanMidpointRigidity.Jet
universe u

def choices {α : Type u} : List (List α) → List (List α)
  | [] => [[]]
  | p :: ps => p.flatMap fun m ↦ (choices ps).map (m :: ·)

def positiveOrders (m : Nat) := (List.range m).map (·+1)
def boundedChoices (m k : Nat) := choices (List.replicate k (positiveOrders m))

opaque forceIndexEnumeration (m arity : Nat) :
    {xs : List (Nat × List Nat) // xs =
      (List.range (arity+1)).flatMap fun s ↦ (boundedChoices m (s+2)).map (s,·)} := ⟨_,rfl⟩

def forceIndices (m arity : Nat) : List (Nat × List Nat) := (forceIndexEnumeration m arity).1

theorem forceIndices_eq (m arity : Nat) : forceIndices m arity =
    (List.range (arity+1)).flatMap fun s ↦ (boundedChoices m (s+2)).map (s,·) :=
  (forceIndexEnumeration m arity).2

namespace ForceCensus

theorem boundedChoices_length (m k : Nat) : (boundedChoices m k).length = m^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((positiveOrders m).flatMap fun i ↦ (boundedChoices m k).map (i::·)).length = _
    simp only [List.length_flatMap, List.length_map, ih, List.map_const', List.sum_replicate_nat,
      positiveOrders, List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem forceIndices_length (m arity : Nat) :
    (forceIndices m arity).length = ((List.range (arity+1)).map fun s ↦ m^(s+2)).sum := by
  rw [forceIndices_eq]
  simp only [List.length_flatMap, List.length_map, boundedChoices_length]

/-- Number of bounded positive compositions with at most the remaining total.
The test excludes the negative-residual branch before the recursive count. -/
def belowCount (m : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, n => ((positiveOrders m).map fun a ↦ if a ≤ n then belowCount m k (n-a) else 0).sum

theorem boundedChoices_count_le (m k n : Nat) :
    (boundedChoices m k).countP (fun ds ↦ decide (ds.sum ≤ n)) = belowCount m k n := by
  induction k generalizing n with
  | zero => simp [boundedChoices, choices, belowCount]
  | succ k ih =>
    change (((positiveOrders m).flatMap fun a ↦ (boundedChoices m k).map (a::·)).countP _) = _
    rw [List.countP_flatMap]
    unfold belowCount
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_def, List.countP_map, List.sum_cons]
    by_cases h : a ≤ n
    · rw [if_pos h, ← ih (n-a)]
      apply List.countP_congr
      intro ds _
      change decide (a + ds.sum ≤ n) = true ↔ decide (ds.sum ≤ n-a) = true
      rw [decide_eq_true_eq, decide_eq_true_eq]
      omega
    · rw [if_neg h]
      apply List.countP_eq_zero.mpr
      intro ds _
      change ¬decide (a + ds.sum ≤ n) = true
      rw [decide_eq_true_eq]
      omega

theorem forceIndices_count_le (m arity n : Nat) :
    (forceIndices m arity).countP (fun a ↦ decide (a.2.sum ≤ n)) =
      ((List.range (arity+1)).map fun s ↦ belowCount m (s+2) n).sum := by
  rw [forceIndices_eq, List.countP_flatMap]
  simp only [Function.comp_def, List.countP_map, boundedChoices_count_le]

private def cutSum (f : Nat → Nat) (m n : Nat) : Nat :=
  ((List.range m).map fun i ↦ if i+1 ≤ n then f (n-(i+1)) else 0).sum

private theorem cutSum_succ (f : Nat → Nat) (m n : Nat) :
    cutSum f (m+1) (n+1) = f n + cutSum f m n := by
  unfold cutSum
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
  simp only [Nat.succ_le_succ_iff, Nat.zero_le, if_true, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

private theorem cutSum_eq (f : Nat → Nat) (m n : Nat) (h : n ≤ m) :
    cutSum f m n = ((List.range n).map f).sum := by
  induction n generalizing m with
  | zero =>
    simp [cutSum, List.map_const', List.sum_replicate_nat]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [cutSum_succ, ih m (by omega), List.range_succ, List.map_append, List.sum_append]
      simp [Nat.add_comm]

theorem belowCount_prefix (m k n : Nat) (h : n ≤ m) :
    belowCount m (k+1) n = ((List.range n).map (belowCount m k)).sum := by
  simpa only [belowCount, positiveOrders, List.map_map, Function.comp_def, cutSum] using
    (cutSum_eq (belowCount m k) m n h)

/-- Pascal's binomial coefficients, with the zero boundary explicit
so that this certificate imports only Lean core. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binomial n k + binomial n (k+1)

theorem belowCount_binomial (m k n : Nat) (h : n ≤ m) :
    belowCount m k n = binomial n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [belowCount_prefix _ _ _ h]; rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [belowCount_prefix _ _ _ h, List.range_succ, List.map_append, List.sum_append,
        ← belowCount_prefix m k n (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_singleton, ih k (by omega),
        ih (k+1) (by omega), binomial, Nat.add_comm]

theorem below_cutoff_by_arity (m arity n : Nat) (h : n ≤ m) :
    (forceIndices m arity).countP (fun a ↦ decide (a.2.sum ≤ n)) =
      ((List.range (arity+1)).map fun s ↦ binomial n (s+2)).sum := by
  simpa only [belowCount_binomial _ _ _ h] using forceIndices_count_le m arity n

private def row (n cutoff : Nat) := ((List.range (cutoff+1)).map (binomial n)).sum

private theorem row_zero (n : Nat) : row n 0 = 1 := by
  simp [row, List.range_succ, binomial]

private theorem row_step (n t : Nat) : row n (t+1) = row n t + binomial n (t+1) := by
  unfold row
  rw [List.range_succ, List.map_append, List.sum_append]
  rfl

private theorem binomial_one (n : Nat) : binomial n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binomial, ih, Nat.add_comm]

private theorem row_pascal (n t : Nat) :
    row (n+1) (t+1) = row n t + row n (t+1) := by
  induction t with
  | zero => simp [row_step, row_zero, binomial_one, Nat.add_comm, Nat.add_left_comm]
  | succ t ih => rw [row_step, ih, binomial, row_step n (t+1), row_step n t]; omega

private theorem row_untruncated (n t : Nat) (h : n ≤ t) : row n t = 2^n := by
  induction n generalizing t with
  | zero =>
    induction t with
    | zero => rfl
    | succ t ih => rw [row_step, ih (by omega)]; rfl
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [row_pascal, ih t (by omega), ih (t+1) (by omega), Nat.pow_succ, Nat.mul_two]

private theorem truncated_length_rows (n arity : Nat) :
    ((List.range (arity+1)).map (fun s ↦ binomial n (s+2))).sum + (n+1) = row n (arity+2) := by
  induction arity with
  | zero =>
    change binomial n 2 + 0 + (n+1) = row n (1+1)
    rw [row_step, row_step n 0, row_zero, binomial_one, show (1:Nat)+1=2 by decide]
    omega
  | succ a ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    change ((List.range (a+1)).map (fun s ↦ binomial n (s+2))).sum +
      (binomial n (a+3) + 0) + (n+1) = row n ((a+2)+1)
    rw [row_step, show a+2+1=a+3 by omega]
    omega

/-- Every positive composition of degree at most n with at least two inputs
occurs once whenever the order and arity caps accommodate it. -/
theorem cutoff_closed_form (m arity n : Nat) (hm : n ≤ m) (ha : n ≤ arity+2) :
    (forceIndices m arity).countP (fun a ↦ decide (a.2.sum ≤ n)) + (n+1) = 2^n := by
  rw [below_cutoff_by_arity _ _ _ hm, truncated_length_rows, row_untruncated _ _ ha]

private theorem cutoff_step {α : Type u} (degree : α → Nat) (l : List α) (n : Nat) :
    l.countP (fun x ↦ decide (degree x ≤ n+1)) =
      l.countP (fun x ↦ decide (degree x ≤ n)) + l.countP (fun x ↦ decide (degree x = n+1)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hlo : degree x ≤ n
    · have hle : degree x ≤ n+1 := by omega
      have hne : degree x ≠ n+1 := by omega
      simp only [List.countP_cons, decide_eq_true_eq, hlo, hle, hne, if_true, if_false]
      omega
    · by_cases he : degree x = n+1
      · simp only [List.countP_cons, decide_eq_true_eq, if_pos he, if_neg hlo,
          if_pos (show degree x ≤ n+1 by omega)]
        omega
      · have hhi : ¬degree x ≤ n+1 := by omega
        simp only [List.countP_cons, decide_eq_true_eq, hlo, he, hhi, if_false]
        omega

/-- At each admissible positive degree, every composition with at least two
parts survives, and the one single-part composition is omitted. -/
theorem exact_degree_closed_form (m arity n : Nat) (hm : n+1 ≤ m) (ha : n+1 ≤ arity+2) :
    (forceIndices m arity).countP (fun a ↦ decide (a.2.sum = n+1)) + 1 = 2^n := by
  have h0 := cutoff_closed_form m arity n (by omega) (by omega)
  have h1 := cutoff_closed_form m arity (n+1) hm ha
  rw [cutoff_step (fun a : Nat × List Nat ↦ a.2.sum), Nat.pow_succ, Nat.mul_two] at h1
  omega

theorem count_partition {α : Type u} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x ↦ !(p x)) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h] <;> omega

theorem sixth_total : (forceIndices 6 4).length = 55980 := by
  rw [forceIndices_length]; decide

theorem sixth_cumulative :
    (List.range 7).map (fun n ↦ (forceIndices 6 4).countP (fun a ↦ decide (a.2.sum ≤ n))) =
        [0,0,1,4,11,26,57] := by
  simp only [forceIndices_count_le]; decide

theorem sixth_low :
    (forceIndices 6 4).countP (fun a ↦ decide (a.2.sum ≤ 6)) = 57 := by
  rw [forceIndices_count_le]; decide

theorem sixth_high :
    (forceIndices 6 4).countP (fun a ↦ decide (6 < a.2.sum)) = 55923 := by
  have h := count_partition (fun a : Nat × List Nat ↦ decide (a.2.sum ≤ 6)) (forceIndices 6 4)
  rw [sixth_low, sixth_total] at h
  have e : (fun a : Nat × List Nat ↦ !decide (a.2.sum ≤ 6)) = (fun a ↦ decide (6 < a.2.sum)) := by
    funext a
    by_cases h : a.2.sum ≤ 6 <;> simp [h, Nat.lt_of_not_ge, Nat.not_lt.mpr]
  rw [e] at h
  omega
end ForceCensus
end EuclideanMidpointRigidity.Jet
