import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace W9061591.WilsonReflection

inductive Side
  | positive | fixed | negative
deriving DecidableEq

def Side.opposite : Side → Side
  | .positive => .negative
  | .fixed => .fixed
  | .negative => .positive

def timeSide (h v : ℕ) : Side := if v < h then .positive else .negative

def siteSide (h v : ℕ) : Side := if v=0 ∨ v=h then .fixed else timeSide h v

def Compatible (edge plaquette : Side) : Prop := edge = .fixed ∨ edge = plaquette

theorem bottom_compatible (h v : ℕ) : Compatible (siteSide h v) (timeSide h v) := by
  unfold Compatible siteSide
  split <;> simp

private theorem step_val {l : ℕ} [NeZero l] (hl : 1 < l) (v : ZMod l) :
    (v+1).val = if v.val + 1 < l then v.val + 1 else 0 := by
  rw [ZMod.val_add,ZMod.val_one'' (by omega : l ≠ 1)]
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have h := ZMod.val_lt v
    have he : v.val+1 = l := by omega
    rw [he,Nat.mod_self]

theorem top_compatible {l h : ℕ} [NeZero l] (positive : 0 < h) (even : l=2*h) (v : ZMod l) :
    Compatible (siteSide h (v+1).val) (timeSide h v.val) := by
  have hv := ZMod.val_lt v
  rw [step_val (by omega) v]
  unfold Compatible siteSide timeSide
  split_ifs <;> simp_all <;> omega

theorem complement_site {l h : ℕ} [NeZero l] (positive : 0 < h) (even : l=2*h) (v : ZMod l) :
    siteSide h (-v).val = (siteSide h v.val).opposite := by
  have hv := ZMod.val_lt v
  rw [ZMod.neg_val]
  by_cases zero : v=0
  · subst v
    simp [siteSide,Side.opposite]
  · have nz : v.val ≠ 0 := fun he => zero ((ZMod.val_eq_zero v).mp he)
    rw [if_neg zero]
    unfold siteSide timeSide
    split_ifs <;> simp_all [Side.opposite] <;> omega

private theorem reversed_step_val {l : ℕ} [NeZero l] (hl : 1 < l) (v : ZMod l) :
    (-v-1).val = l - (v.val+1) := by
  rw [show -v-1 = -(v+1) by abel,ZMod.neg_val]
  have hs := step_val hl v
  have hv := ZMod.val_lt v
  by_cases h : v.val+1 < l
  · rw [if_pos h] at hs
    have hn : v+1 ≠ 0 := fun he => by
      have := (ZMod.val_eq_zero _).mpr he
      omega
    rw [if_neg hn,hs]
  · rw [if_neg h] at hs
    rw [if_pos ((ZMod.val_eq_zero _).mp hs)]
    omega

theorem complement_time {l h : ℕ} [NeZero l] (positive : 0 < h) (even : l=2*h) (v : ZMod l) :
    timeSide h (-v-1).val = (timeSide h v.val).opposite := by
  rw [reversed_step_val (by omega) v]
  have hv := ZMod.val_lt v
  unfold timeSide
  split_ifs <;> simp_all [Side.opposite] <;> omega

theorem fixed_reflection {l h : ℕ} [NeZero l] (positive : 0 < h) (even : l=2*h) (v : ZMod l)
    (fixed : siteSide h v.val = .fixed) : -v=v := by
  by_cases zero : v=0
  · simp [zero]
  · have nz : v.val ≠ 0 := fun he => zero ((ZMod.val_eq_zero v).mp he)
    have mid : v.val = h := by
      by_contra ne
      simp [siteSide,nz,ne,timeSide] at fixed
      split at fixed <;> contradiction
    apply ZMod.val_injective
    rw [ZMod.neg_val,if_neg zero,mid,even]
    omega

end W9061591.WilsonReflection
