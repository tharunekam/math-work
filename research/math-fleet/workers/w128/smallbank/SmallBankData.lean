import IntervalSearch

namespace FourTermInterval.SmallBank

/-- The pairs list the length followed by the maximum number of chosen positions. -/
def rows30 : List (Nat × Nat) :=
  [(1, 1), (2, 2), (3, 3), (4, 3), (5, 4), (6, 5), (7, 5), (8, 6), (9, 7), (10, 8),
   (11, 8), (12, 8), (13, 9), (14, 9), (15, 10), (16, 10), (17, 11), (18, 11), (19, 12), (20, 12),
   (21, 13), (22, 13), (23, 14), (24, 14), (25, 15), (26, 15), (27, 16), (28, 17), (29, 17), (30, 18)]

theorem covers30 : rows30.map Prod.fst = List.range' 1 30 := by decide

/-- Bit i represents the integer i+1. The witnesses for lengths 5–31 are from
Fausto A. C. Cariboni's table for OEIS A003003, which credits Samuel S. Wagstaff
for these values. https://oeis.org/A003003/a003003_1.txt -/
def witnessMask : Nat → Nat
  | 1 => 1
  | 2 => 3
  | 3 => 7
  | 4 => 7
  | 5 => 23
  | 6 => 55
  | 7 => 103
  | 8 => 183
  | 9 => 439
  | 10 => 951
  | 11 => 1847
  | 12 => 3639
  | 13 => 5863
  | 14 => 14519
  | 15 => 27099
  | 16 => 50103
  | 17 => 115639
  | 18 => 181175
  | 19 => 377783
  | 20 => 754615
  | 21 => 1803191
  | 22 => 3376055
  | 23 => 7452855
  | 24 => 11961271
  | 25 => 29735095
  | 26 => 60588983
  | 27 => 96843959
  | 28 => 231061687
  | 29 => 459389111
  | 30 => 767932599
  | 31 => 1982694327
  | _ => 0

private def avoids (s : Nat → Bool) (n a d : Nat) : Prop :=
  0 < d → a + 3*d < n → s a = true → s (a+d) = true →
    s (a+2*d) = true → s (a+3*d) = true → False

private instance (s : Nat → Bool) (n a d : Nat) : Decidable (avoids s n a d) := by
  unfold avoids
  infer_instance

def checkWitness (n b mask : Nat) : Bool :=
  let s := mask.testBit
  decide (count s 0 n = b) &&
    (List.range n).all fun a => (List.range n).all fun d => decide (avoids s n a d)

theorem attained_of_check {n b mask : Nat} (h : checkWitness n b mask = true) :
    ∃ s : Nat → Bool, Free s n ∧ count s 0 n = b := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, hf⟩ := h
  refine ⟨mask.testBit, ?_, hc⟩
  intro a d hd he
  have ha : a < n := by omega
  have hdp : d < n := by omega
  have checked := List.all_eq_true.mp (List.all_eq_true.mp hf a (List.mem_range.mpr ha))
    d (List.mem_range.mpr hdp)
  exact (of_decide_eq_true checked : avoids mask.testBit n a d) hd he

private theorem checked30 :
    rows30.all (fun row => checkWitness row.1 row.2 (witnessMask row.1)) = true := by
  decide +kernel

theorem attained30 {n b : Nat} (h : (n,b) ∈ rows30) :
    ∃ s : Nat → Bool, Free s n ∧ count s 0 n = b :=
  attained_of_check (List.all_eq_true.mp checked30 (n,b) h)

theorem attained31 : ∃ s : Nat → Bool, Free s 31 ∧ count s 0 31 = 18 :=
  attained_of_check (mask := witnessMask 31) (by decide +kernel)

#print axioms attained30
#print axioms attained31

end FourTermInterval.SmallBank
