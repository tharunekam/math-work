module
prelude
public import ShiftCarry
public import ShiftDigits
@[expose] public section

namespace SunA154258.ConsecutiveShifts

def columnSum (f : Nat → Bool → Int) : List Bool → Int
  | [] => 0
  | b :: ds => f (ds.length+2) b * fibZ (ds.length+2) + columnSum f ds

def marker (s i : Nat) (_ : Bool) : Int := if i = s then 1 else 0

theorem column_sub (f g : Nat → Bool → Int) (ds : List Bool) :
    columnSum (fun i b => f i b - g i b) ds = columnSum f ds - columnSum g ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    simp only [columnSum,Int.sub_mul,ih]
    omega

theorem column_scale (a : Int) (f : Nat → Bool → Int) (ds : List Bool) :
    columnSum (fun i b => a*f i b) ds = a*columnSum f ds := by
  induction ds with
  | nil => simp [columnSum]
  | cons b ds ih =>
    simp only [columnSum,ih,Int.mul_add,Int.mul_assoc]

theorem marker_value (s : Nat) (ds : List Bool) :
    columnSum (marker s) ds = if 2 ≤ s ∧ s ≤ ds.length+1 then fibZ s else 0 := by
  induction ds with
  | nil =>
    have hn : ¬ (2 ≤ s ∧ s ≤ ([] : List Bool).length+1) := by simp; omega
    rw [if_neg hn]
    rfl
  | cons b ds ih =>
    rw [columnSum, ih]
    simp only [List.length_cons]
    exact if h : ds.length+2 = s then by
      have earlier : ¬ (2 ≤ s ∧ s ≤ ds.length+1) := by omega
      have here : 2 ≤ s ∧ s ≤ ds.length+1+1 := by omega
      rw [if_neg earlier, if_pos here]
      simp [marker,h]
    else by
      have same : (2 ≤ s ∧ s ≤ ds.length+1+1) ↔ (2 ≤ s ∧ s ≤ ds.length+1) := by omega
      simp [marker,h,same]

def digit (_ : Nat) (b : Bool) : Int := if b then 1 else 0

theorem digit_value (ds : List Bool) : columnSum digit ds = (wordValue ds : Int) := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    cases b <;> simp [columnSum,wordValue,digit,fibZ,ih,Int.natCast_add]

def score (s k i : Nat) (b : Bool) : Int :=
  5*digit i b - 5*marker s i b - marker (2*k+1) i b - marker (2*k+3) i b

theorem marked_identity (ds : List Bool) (s k : Nat)
    (hs : 2 ≤ s ∧ s ≤ ds.length+1) (hk : 1 ≤ k) (ht : 2*k+3 ≤ ds.length+1) :
    columnSum (score s k) ds + 2*sign (k+1) =
      5*((wordValue ds:Int) - fibZ s - fibZ (k+1)*fibZ (k+1)) := by
  change columnSum (fun i b => 5*digit i b - 5*marker s i b -
    marker (2*k+1) i b - marker (2*k+3) i b) ds + _ = _
  rw [column_sub, column_sub, column_sub, column_scale, column_scale, digit_value]
  rw [marker_value s, marker_value (2*k+1), marker_value (2*k+3)]
  have hl : 2 ≤ 2*k+1 ∧ 2*k+1 ≤ ds.length+1 := by omega
  have hh : 2 ≤ 2*k+3 ∧ 2*k+3 ≤ ds.length+1 := by omega
  simp only [if_pos hs, if_pos hl, if_pos hh]
  have squares := square_columns k
  omega

#print axioms marked_identity
end SunA154258.ConsecutiveShifts

