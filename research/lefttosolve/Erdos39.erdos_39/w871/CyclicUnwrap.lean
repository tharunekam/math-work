module
prelude
public import CyclicRuler
public import Init.Data.Int.DivMod.Lemmas

public section

namespace Erdos39.CyclicRuler

open CyclicPrimitive

@[expose] def offset (u : Int) (i : Nat) : Int := (point i-u)%modulus

theorem offset_bounds (u : Int) (i : Nat) :
    0≤offset u i ∧ offset u i<modulus :=
  ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

theorem point_injective {i j : Nat} (hi : i<period) (hj : j<period)
    (he : point i=point j) : i=j := by
  have hh := congrArg (fun t : Int => t%(period:Int)) he
  change point i%(period:Int)=point j%(period:Int) at hh
  rw [first_coordinate, first_coordinate, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hh
  omega

/-- Unwrapping an arc, including one crossing zero, preserves its oriented
differences modulo m, independently of its origin. -/
theorem offset_difference (u : Int) (i j : Nat) :
    (offset u i-offset u j)%modulus=(point i-point j)%modulus := by
  unfold offset
  rw [Int.emod_sub_emod, Int.sub_emod_emod]
  congr 1
  omega

theorem offset_injective {u : Int} {i j : Nat} (hi : i<period) (hj : j<period)
    (he : offset u i=offset u j) : i=j := by
  apply point_injective hi hj
  have hh : point i%modulus=point j%modulus :=
    (Int.emod_sub_cancel_right u).mp he
  rwa [Int.emod_eq_of_lt (point_bounds hi).1 (point_bounds hi).2,
    Int.emod_eq_of_lt (point_bounds hj).1 (point_bounds hj).2] at hh

/-- Even across different origins, two equal differences of unwrapped marks
come from the same ordered pair of indices. -/
theorem offset_gap_unique {u v : Int} {i j a b : Nat}
    (hi : i<period) (hj : j<period) (ha : a<period) (hb : b<period)
    (hij : offset u j<offset u i)
    (he : offset u i-offset u j=offset v a-offset v b) : i=a ∧ j=b := by
  have hne : i≠j := by intro eq; subst i; omega
  apply oriented_difference hi hj ha hb hne
  have hm := congrArg (fun t : Int => t%modulus) he
  change (_-_)%modulus=(_-_)%modulus at hm
  rwa [offset_difference, offset_difference] at hm

end Erdos39.CyclicRuler
