prelude
import WitegBudgetGeometric

namespace WitegHiddenGeometric
open WitegForest.BudgetGeometric
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Std.Associative (α := Rat) (· + ·) := ⟨Rat.add_assoc⟩
local instance : Std.Commutative (α := Rat) (· + ·) := ⟨Rat.add_comm⟩

theorem add_mono {a b c d : Rat} (h : a≤b) (g : c≤d) : a+c≤b+d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr g)

theorem mul_mono {a b c d : Rat} (h : a≤b) (g : c≤d) (hc : 0≤c) (hb : 0≤b) :
    a*c≤b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hc) (Rat.mul_le_mul_of_nonneg_left g hb)

theorem pow_add (r : Rat) (a b : Nat) : r^(a+b) = r^a*r^b := by
  induction b with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem geom_shift (r : Rat) (a b : Nat) : geom r (a+b) = geom r a+r^a*geom r b := by
  induction b with
  | zero => simp only [Nat.add_zero,geom,Rat.mul_zero,Rat.add_zero]
  | succ b ih =>
    rw [Nat.add_succ,geom,ih,pow_add,geom,Rat.mul_add,Rat.add_assoc]

theorem geom_pos {r : Rat} (h : 0≤r) (n : Nat) : 0≤geom r n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg ih (Rat.pow_nonneg h)

theorem geom_le {r : Rat} (h : 0≤r) (hu : r<1) (n : Nat) : geom r n ≤ 1/(1-r) := by
  let t := 1/(1-r)
  have pd : 0<1-r := (Rat.lt_iff_sub_pos ..).mp hu
  have tp : 0≤t := by simpa only [t,Rat.div_def,Rat.one_mul] using Rat.le_of_lt (Rat.inv_pos.mpr pd)
  have fixed : 1+r*t=t := by
    have eq : (1-r)*t=1 := by change (1-r)*(1/(1-r))=1; rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt pd)]
    calc
      _ = (1-r)*t+r*t := congrArg (fun x => x+r*t) eq.symm
      _ = ((1-r)+r)*t := (Rat.add_mul ..).symm
      _ = t := by rw [Rat.sub_add_cancel,Rat.one_mul]
  induction n with
  | zero => exact tp
  | succ n ih =>
    have step : geom r (n+1) = 1+r*geom r n := by
      rw [Nat.add_comm,geom_shift]; simp only [geom,Rat.pow_zero,Rat.zero_add,Rat.pow_one]
    rw [step]
    change 1+r*geom r n ≤ t
    rw [←fixed]
    exact Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left ih h)

theorem shifted_le {r : Rat} (h : 0≤r) (hu : r<1) (s n : Nat) :
    r^s*geom r n ≤ 1/(1-r) - geom r s := by
  apply Rat.le_sub_iff.mpr
  rw [Rat.add_comm,←geom_shift]
  exact geom_le h hu _

/-- Analytic bound for the three disjoint strips of possible omitted exponents. -/
theorem three_strips {r s : Rat} (r0 : 0≤r) (r1 : r<1) (s0 : 0≤s) (s1 : s<1)
    (I K a b c d e f : Nat) :
    geom (1/2) a * geom r b * (s * geom s c) +
      geom (1/2) d * (r^(I+1) * geom r e) +
      (((1/2 : Rat)^K) * geom (1/2) f) * geom r (I+1) ≤ budget K I r s := by
  have half (n : Nat) : geom (1/2) n ≤ 2 := by
    have eq : 1/(1-1/2 : Rat)=2 := by decide +kernel
    have bound := geom_le (r:=(1/2:Rat)) (by decide +kernel) (by decide +kernel) n
    rwa [eq] at bound
  have two : (0:Rat)≤2 := by decide
  have rinv : 0 ≤ 1/(1-r) := Rat.le_trans (geom_pos r0 b) (geom_le r0 r1 b)
  have sterm := Rat.mul_le_mul_of_nonneg_left (geom_le s0 s1 c) s0
  have first := mul_mono (mul_mono (half a) (geom_le r0 r1 b) (geom_pos r0 b) two) sterm
    (Rat.mul_nonneg s0 (geom_pos s0 c)) (Rat.mul_nonneg two rinv)
  have second := mul_mono (half d) (shifted_le r0 r1 (I+1) e)
    (Rat.mul_nonneg (Rat.pow_nonneg r0) (geom_pos r0 e)) two
  have third := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left (half f) (Rat.pow_nonneg (n:=K) (by decide +kernel : (0:Rat)≤1/2)))
    (geom_pos r0 (I+1))
  rw [Rat.mul_comm ((1/2:Rat)^K) 2] at third
  have combined := add_mono (add_mono first second) third
  simpa only [budget,Rat.div_def,Rat.one_mul] using combined

#print axioms three_strips
end WitegHiddenGeometric
