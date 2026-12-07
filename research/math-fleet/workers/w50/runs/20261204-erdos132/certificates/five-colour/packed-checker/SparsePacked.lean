import PackedDigits
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos132.FiveColourPacking

abbrev Term := Nat × Int

def zeroCoefficient : List Term → Int
  | [] => 0
  | (0,c)::ts => c + zeroCoefficient ts
  | (_+1,_)::ts => zeroCoefficient ts

def down : List Term → List Term
  | [] => []
  | (0,_)::ts => down ts
  | (k+1,c)::ts => (k,c)::down ts

def budget : List Term → Int
  | [] => 0
  | (_,c)::ts => |c| + budget ts

def packed (b : Int) : List Term → Int
  | [] => 0
  | (k,c)::ts => c*b^k + packed b ts

noncomputable def evaluate (v : Nat → ℝ) : List Term → ℝ
  | [] => 0
  | (k,c)::ts => (c : ℝ)*v k + evaluate v ts

theorem budget_nonneg (ts : List Term) : 0 ≤ budget ts := by
  induction ts with
  | nil => simp [budget]
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    exact add_nonneg (abs_nonneg c) ih

theorem zeroCoefficient_bound (ts : List Term) : |zeroCoefficient ts| ≤ budget ts := by
  induction ts with
  | nil => simp [zeroCoefficient,budget]
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    cases k with
    | zero => exact (abs_add_le c _).trans (add_le_add_left ih _)
    | succ k =>
      change |zeroCoefficient ts| ≤ |c| + budget ts
      linarith [abs_nonneg c]

theorem budget_down (ts : List Term) : budget (down ts) ≤ budget ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    cases k with
    | zero =>
      change budget (down ts) ≤ |c| + budget ts
      linarith [abs_nonneg c]
    | succ k => exact add_le_add_left ih _

theorem packed_split (b : Int) (ts : List Term) :
    packed b ts = zeroCoefficient ts + b * packed b (down ts) := by
  induction ts with
  | nil => simp [packed,zeroCoefficient,down]
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    cases k <;> simp only [packed,zeroCoefficient,down,pow_zero,mul_one,pow_succ,ih] <;> ring

theorem evaluate_split (v : Nat → ℝ) (ts : List Term) :
    evaluate v ts = (zeroCoefficient ts : ℝ)*v 0 + evaluate (fun i => v (i+1)) (down ts) := by
  induction ts with
  | nil => simp [evaluate,zeroCoefficient,down]
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    cases k <;> simp only [evaluate,zeroCoefficient,down,Int.cast_add,ih] <;> ring

theorem down_index_bound {n : Nat} (ts : List Term) (h : ∀ t ∈ ts, t.1 < n+1) :
    ∀ t ∈ down ts, t.1 < n := by
  induction ts with
  | nil => simp [down]
  | cons t ts ih =>
    rcases t with ⟨k,c⟩
    have tail : ∀ t ∈ ts, t.1 < n+1 := fun t ht => h t (.tail _ ht)
    cases k with
    | zero => exact ih tail
    | succ k =>
      intro u hu
      rcases List.mem_cons.mp hu with same | inTail
      · subst u
        exact Nat.lt_of_succ_lt_succ (h _ (.head _))
      · exact ih tail u inTail

/-- A single exact integer evaluation forces every specialization of the
indexed coefficient list to vanish. Equal exponents may occur many times. -/
theorem all_evaluations_zero (b : Int) (N : Nat) (ts : List Term)
    (limit : ∀ t ∈ ts,t.1 < N) (cap : budget ts < b) (zero : packed b ts = 0)
    (v : Nat → ℝ) : evaluate v ts = 0 := by
  induction N generalizing ts v with
  | zero =>
    cases ts with
    | nil => rfl
    | cons t ts => exact False.elim (Nat.not_lt_zero _ (limit t (.head _)))
  | succ n ih =>
    have pos := (budget_nonneg ts).trans_lt cap
    obtain ⟨lo,hi⟩ := abs_le.mp (zeroCoefficient_bound ts)
    obtain ⟨c0,t0⟩ := zero_step pos (by omega : -b < zeroCoefficient ts)
      (hi.trans_lt cap) ((packed_split b ts).symm.trans zero)
    have tail := ih (down ts) (down_index_bound ts limit) ((budget_down ts).trans_lt cap)
      t0 (fun i => v (i+1))
    rw [evaluate_split,c0,Int.cast_zero,zero_mul,zero_add,tail]

end Erdos132.FiveColourPacking
#print axioms Erdos132.FiveColourPacking.all_evaluations_zero
