import GroupedMask
import MaskCapacity20Complete

namespace FourTermInterval.MaskCapacity.Width23
open FourTermInterval.GroupedMask

abbrev Row := Nat × Nat

def partitions : List (List Nat) :=
  (List.range 18).map (fun k => [3+k,20-k]) ++ [[1,20,2],[2,20,1],[2,19,2]]

def baseValue (word : Nat) : List (List Nat) → Nat
  | [] => 23
  | p::ps =>
    if p.sum = 23 ∧ p.all (fun i => decide (i ≤ 20)) = true then
      min (cost FourTermInterval.MaskCapacity.Table20.cap word 0 p) (baseValue word ps)
    else baseValue word ps

private theorem local_min {word a b : Nat} (x : Local 23 word a) (y : Local 23 word b) :
    Local 23 word (min a b) :=
  fun s f sub => Nat.le_min.mpr ⟨x s f sub,y s f sub⟩

private theorem local_mono {word a b : Nat} (x : Local 23 word a) (le : a ≤ b) :
    Local 23 word b := fun s f sub => Nat.le_trans (x s f sub) le

theorem base_local (word : Nat) (parts : List (List Nat)) : Local 23 word (baseValue word parts) := by
  induction parts with
  | nil => exact fun s _ _ => count_le s 0 23
  | cons p ps ih =>
    by_cases good : p.sum = 23 ∧ p.all (fun i => decide (i ≤ 20)) = true
    · rw [baseValue,if_pos good]
      apply local_min _ ih
      intro s free supported
      have small (n : Nat) (mem : n ∈ p) : n ≤ 20 :=
        of_decide_eq_true (List.all_eq_true.mp good.2 n mem)
      have b := partition_upper (word := word) FourTermInterval.MaskCapacity.Table20.upper
        free p 0 small (by omega) (fun j _ upper on => supported j (by omega) on)
      simpa only [good.1] using b
    · simpa only [baseValue,if_neg good] using ih

def value (policy : Nat → Option Row) : Nat → Nat → Nat
  | 0, m => baseValue m partitions
  | fuel+1, m =>
    match policy m with
    | none => baseValue m partitions
    | some (a,d) =>
      if 0 < d ∧ a+3*d < 23 then
        min (baseValue m partitions)
          (max (max (value policy fuel (m ^^^ 2^a)) (value policy fuel (m ^^^ 2^(a+d))))
            (max (value policy fuel (m ^^^ 2^(a+2*d))) (value policy fuel (m ^^^ 2^(a+3*d)))))
      else baseValue m partitions

theorem value_local (policy : Nat → Option Row) (fuel m : Nat) : Local 23 m (value policy fuel m) := by
  induction fuel generalizing m with
  | zero => exact base_local m partitions
  | succ fuel ih =>
    cases h : policy m with
    | none => simpa only [value,h] using base_local m partitions
    | some row =>
      obtain ⟨a,d⟩ := row
      by_cases ok : 0 < d ∧ a+3*d < 23
      · simp only [value,h,if_pos ok]
        apply local_min (base_local m partitions)
        apply by_progression (a:=a) (d:=d) ok.1 ok.2
        · exact local_mono (ih _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        · exact local_mono (ih _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        · exact local_mono (ih _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        · exact local_mono (ih _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · simpa only [value,h,if_neg ok] using base_local m partitions

theorem oracle (policy : Nat → Option Row) : Oracle 23 (value policy 4) :=
  fun m _ => value_local policy 4 m

#print axioms oracle
end FourTermInterval.MaskCapacity.Width23
