import W51WallFibreExceptions
import W51WallSupport
import W51WallPreimages
import W51ForcedPacked

/-! Encode a finite k-step input by its packed terminal row and the k
boundary observations. This is injective; off the explicit exception
list every boundary code occurs over each represented terminal row. -/
namespace W51.WallIntegerFibre

open W51.WallFibreExceptions W51.WallFullFibre W51.WallSupport
open W51.ForcedHalf W51.ForcedPacked W51.SevenHistory

def history (w : Nat → Bool) (k x : Nat) := pack (fun t => cells w x t 0) k 0

def label (w : Nat → Bool) (k x : Nat) : Nat × Nat := (rows w x k,history w k x)

theorem history_bound (w : Nat → Bool) (k x : Nat) : history w k x<2^k :=
  packed_bound _ _ _

private theorem bits_bounded (n W : Nat) (small : n<2^W) : Bounded n.testBit W :=
  fun _ hi => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two hi))

theorem output_bound (w : Nat → Bool) (M k x : Nat) (hx : x<2^M) : rows w x k<2^(M+k) :=
  Nat.lt_pow_two_of_testBit _ (finite_time (physical w x) M (bits_bounded x M hx) k)

private theorem packed_bits (u : Nat → Bool) (M : Nat) (bound : Bounded u M) (j : Nat) :
    (pack u M 0).testBit j=u j := by
  by_cases inside : j<M
  · simpa only [Nat.zero_add] using packed_value u M 0 j inside
  · rw [bound j (by omega)]
    exact bits_bounded _ M (packed_bound _ _ _) j (by omega)

theorem label_injective (w : Nat → Bool) (k : Nat) {x y : Nat}
    (same : label w k x=label w k y) : x=y := by
  have row : rows w x k=rows w y k := congrArg Prod.fst same
  have obs : history w k x=history w k y := congrArg Prod.snd same
  apply Nat.eq_of_testBit_eq
  apply W51.WallPreimages.rewind (physical w x) (physical w y) k 0
  · intro i inside
    have bit := congrArg (fun v : Nat => v.testBit i) obs
    change (pack (fun t => cells w x t 0) k 0).testBit i=
      (pack (fun t => cells w y t 0) k 0).testBit i at bit
    rw [packed_value _ _ _ _ inside,packed_value _ _ _ _ inside] at bit
    exact bit
  · intro j
    change (rows w x (0+k)).testBit j=(rows w y (0+k)).testBit j
    rw [Nat.zero_add,row]

private theorem from_bits (w : Nat → Bool) (u : Nat → Bool) (z : Nat)
    (eq : ∀ j, z.testBit j=u j) (t j : Nat) : cells w z t j=simulate w u t j := by
  induction t generalizing j with
  | zero => exact eq j
  | succ t ih =>
    have a := physical w z
    have b := simulate_evolves w u
    cases j with
    | zero => rw [a.1,b.1,ih 0,ih 1]
    | succ j => rw [a.2,b.2,ih j,ih (j+1),ih (j+2)]

/-- A single represented output outside the exceptional dictionary
has every one of its 2^k packed codes, with exactly the original
input width M. -/
theorem all_codes_forced (w v : Nat → Bool) (M k m r x : Nat) (positive : 0<k)
    (width : M+k=r+5*k*m) (hx : x<2^M)
    (outside : rows w x k∉bank (2^(5*k)) (missing k) (2^r) m) (a : Nat) (ha : a<2^k) :
    ∃ z, z<2^M ∧ label v k z=(rows w x k,a) := by
  let X := cells w x
  have ex := physical w x
  have bx : Bounded (X 0) M := bits_bounded x M hx
  have bn : rows w x k<2^r*(2^(5*k))^m := by
    rw [← Nat.pow_mul,← Nat.pow_add,← width]
    exact output_bound w M k x hx
  have good := complete_or_bank ex k (2^r) m (rows w x k) positive bn (fun _ => rfl) ⟨M,bx⟩
  have full := (good.resolve_left outside) v a.testBit
  let u := lift v a.testBit k (X k)
  have ey := simulate_evolves v u
  have final : simulate v u k=X k := full.2.1
  have ub : Bounded u M := (width_iff ey M k full.1).mpr (by
    rw [final]
    exact finite_time ex M bx k)
  let z := pack u M 0
  have small : z<2^M := packed_bound _ _ _
  have trajectory := from_bits v u z (packed_bits u M ub)
  refine ⟨z,small,Prod.ext ?_ ?_⟩
  · change rows v z k=rows w x k
    apply Nat.eq_of_testBit_eq
    intro j
    exact (trajectory k j).trans (congrFun final j)
  · change history v k z=a
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i<k
    · rw [history,packed_value _ _ _ _ inside,Nat.zero_add,trajectory,full.2.2 i inside]
    · rw [bits_bounded _ k (history_bound _ _ _) i (by omega),bits_bounded a k ha i (by omega)]

theorem all_codes_bank (w : Nat → Bool) (M k m r x : Nat) (positive : 0<k)
    (width : M+k=r+5*k*m) (hx : x<2^M)
    (outside : rows w x k∉bank (2^(5*k)) (missing k) (2^r) m) (a : Nat) (ha : a<2^k) :
    ∃ z, z<2^M ∧ label w k z=(rows w x k,a) := by
  exact all_codes_forced w w M k m r x positive width hx outside a ha

theorem all_codes (w : Nat → Bool) (M k m x : Nat) (positive : 0<k)
    (width : M+k=5*k*m) (hx : x<2^M)
    (outside : rows w x k∉exceptions (2^(5*k)) (missing k) m) (a : Nat) (ha : a<2^k) :
    ∃ z, z<2^M ∧ label w k z=(rows w x k,a) := by
  exact all_codes_bank w M k m 0 x positive (by simpa only [Nat.zero_add] using width) hx outside a ha

#print axioms history_bound
#print axioms output_bound
#print axioms label_injective
#print axioms all_codes_forced
#print axioms all_codes_bank
#print axioms all_codes
end W51.WallIntegerFibre
