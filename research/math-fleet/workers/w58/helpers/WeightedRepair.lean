import Mathlib

/-! Local residual-cut cost identities and finite Q2 coverage certificates.
The interpretation as cube graph surgery is a separate written argument. -/

namespace MathFleet.W58.WeightedRepair

def bval (b : Bool) : ℤ := if b then 1 else 0

theorem matched_cost (w : ℤ) (u v : Bool) :
    1 - bval u - bval (!v) + w * bval (u && !v) =
      bval (!u && v) + (w - 1) * bval (u && !v) := by
  cases u <;> cases v
  all_goals simp [bval]
  all_goals omega

theorem unmatched_even (u : Bool) : 1 - bval u = bval (!u) := by
  cases u <;> decide

theorem unmatched_odd (v : Bool) : 1 - bval (!v) = bval v := by
  cases v <;> decide

theorem partition_cost {M U V : Type*}
    (m : Finset M) (u : Finset U) (v : Finset V)
    (a b : M → Bool) (c : U → Bool) (d : V → Bool)
    (w other : ℤ) :
    (m.sum (fun x => 1 - bval (a x) - bval (!(b x)) +
      w * bval (a x && !(b x)))) +
      (u.sum (fun x => 1 - bval (c x))) +
      (v.sum (fun x => 1 - bval (!(d x)))) + other =
    (m.sum (fun x => bval (!(a x) && b x) +
      (w - 1) * bval (a x && !(b x)))) +
      (u.sum (fun x => bval (!(c x)))) +
      (v.sum (fun x => bval (d x))) + other := by
  have hm : (m.sum (fun x => 1 - bval (a x) - bval (!(b x)) +
      w * bval (a x && !(b x)))) =
      (m.sum (fun x => bval (!(a x) && b x) +
        (w - 1) * bval (a x && !(b x)))) := by
    apply Finset.sum_congr rfl
    intro x _
    exact matched_cost w (a x) (b x)
  have hu : (u.sum (fun x => 1 - bval (c x))) =
      (u.sum (fun x => bval (!(c x)))) := by
    apply Finset.sum_congr rfl
    intro x _
    exact unmatched_even (c x)
  have hv : (v.sum (fun x => 1 - bval (!(d x)))) =
      (v.sum (fun x => bval (d x))) := by
    apply Finset.sum_congr rfl
    intro x _
    exact unmatched_odd (d x)
  rw [hm, hu, hv]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

def pop4 (m : ℕ) : ℕ := bit m 0 + bit m 1 + bit m 2 + bit m 3

/-- Edge masks use order (0,1),(0,2),(1,3),(2,3). -/
def induced (h l : ℕ) : ℕ :=
    (if (h &&& 3) = 3 then bit l 0 else 0) +
  2 * (if (h &&& 5) = 5 then bit l 1 else 0) +
  4 * (if (h &&& 10) = 10 then bit l 2 else 0) +
  8 * (if (h &&& 12) = 12 then bit l 3 else 0)

def adjacent (c : ℕ) : Bool :=
  ((c &&& 3) == 3) || ((c &&& 5) == 5) ||
  ((c &&& 10) == 10) || ((c &&& 12) == 12)

def hits (r z : ℕ) : Bool :=
  ((bit z 0 == 0) || ((r &&& 3) != 0)) &&
  ((bit z 1 == 0) || ((r &&& 5) != 0)) &&
  ((bit z 2 == 0) || ((r &&& 10) != 0)) &&
  ((bit z 3 == 0) || ((r &&& 12) != 0))

/-- A score of zero means infeasible; otherwise one plus maximum retained size. -/
def best (h l z : ℕ) : ℕ :=
  (List.range 16).foldl (fun acc r =>
    if ((r &&& h) == r) && (induced r l == 0) && hits r z
    then max acc (1 + pop4 r) else acc) 0

def absent (a b : ℕ) : ℕ := 15 - (a ||| b)

theorem discount_certificate : ∀ (h a b : Fin 16),
    a.val < 15 → b.val < 15 →
    best h.val (a.val &&& b.val) 0 + pop4 (induced h.val (a.val &&& b.val)) =
      1 + pop4 h.val + (if adjacent (induced h.val (a.val &&& b.val)) then 1 else 0) := by
  intro h
  fin_cases h <;> decide +kernel

theorem coverage_certificate : ∀ (h a b : Fin 16),
    a.val < 15 → b.val < 15 →
    best h.val (a.val &&& b.val) (absent a.val b.val) = 0 ∨
    best h.val (a.val &&& b.val) (absent a.val b.val) =
      best h.val (a.val &&& b.val) 0 := by
  intro h
  fin_cases h <;> decide +kernel


/-- At unit deletion cost, the residual budget dominates the nonmatching
conflict count. In a neutral repair relative to a maximum matching the
budget is zero; relative to a smaller matching it is the size deficit. -/
theorem neutral_partition_budget {M U V : Type*}
    (m : Finset M) (u : Finset U) (v : Finset V)
    (a b : M → Bool) (c : U → Bool) (d : V → Bool)
    (other gap : ℤ)
    (h : (m.sum (fun x => 1 - bval (a x) - bval (!(b x)) +
      1 * bval (a x && !(b x)))) +
      (u.sum (fun x => 1 - bval (c x))) +
      (v.sum (fun x => 1 - bval (!(d x)))) + other = gap) :
    other ≤ gap := by
  have he := partition_cost m u v a b c d 1 other
  rw [h] at he
  simp only [sub_self, zero_mul, add_zero] at he
  have hb (z : Bool) : 0 ≤ bval z := by
    cases z <;> decide
  have hm : 0 ≤ m.sum (fun x => bval (!(a x) && b x)) :=
    Finset.sum_nonneg (fun x _ => hb _)
  have hu : 0 ≤ u.sum (fun x => bval (!(c x))) :=
    Finset.sum_nonneg (fun x _ => hb _)
  have hv : 0 ≤ v.sum (fun x => bval (d x)) :=
    Finset.sum_nonneg (fun x _ => hb _)
  omega

end MathFleet.W58.WeightedRepair

#print axioms MathFleet.W58.WeightedRepair.matched_cost
#print axioms MathFleet.W58.WeightedRepair.partition_cost
#print axioms MathFleet.W58.WeightedRepair.discount_certificate
#print axioms MathFleet.W58.WeightedRepair.coverage_certificate

#print axioms MathFleet.W58.WeightedRepair.neutral_partition_budget
