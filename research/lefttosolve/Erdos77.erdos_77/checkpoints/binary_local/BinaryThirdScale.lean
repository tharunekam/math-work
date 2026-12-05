prelude
import BinaryScaleBarrier
import BinaryTriple

namespace Erdos77BinaryScale

open Erdos77Binary

/-- At each upper scale the preceding three exponent increments were all maximal. -/
theorem upper_minus_three (j : Nat) :
    exponent (12*4^j-3) = 9*4^j-3 := by
  let k := 12*4^j
  have g : 0 < (4:Nat)^j := Nat.pow_pos (by decide)
  have h0 : exponent k = 9*4^j := upper_scale j
  have h1 := (exponent_step (k-1)).2
  have h2 := (exponent_step (k-2)).2
  have h3 := (exponent_step (k-3)).2
  have hk : 3 ≤ k := by dsimp only [k]; omega
  rw [show k-1+1=k by omega] at h1
  rw [show k-2+1=k-1 by omega] at h2
  rw [show k-3+1=k-2 by omega] at h3
  have upper := (exponent_bounds (k-3)).2
  change exponent (k-3) = 9*4^j-3
  dsimp only [k] at *
  omega

private theorem cap_window_top {i j : Nat} (hi : 2 ≤ i) (hij : i ≤ j) :
    cap i j ≤ max j (size i+2) := by
  unfold cap
  rw [Nat.min_eq_left hij, Nat.max_eq_right hij]
  change (if i ≤ 1 then i else max j (min (size i + (if 3 ≤ i then 2 else 0)) (size j))) ≤ _
  rw [if_neg (show ¬ i ≤ 1 by omega)]
  split <;> omega

theorem upper_third_cap (j : Nat) :
    cap (12*4^j-3) (12*4^j) ≤ 2^(9*4^j-3)+2 := by
  have g : 0 < (4:Nat)^j := Nat.pow_pos (by decide)
  have p := cap_window_top (i := 12*4^j-3) (j := 12*4^j) (by omega) (by omega)
  have grows (m : Nat) (hm : 3 ≤ m) : 2*m+1 ≤ 2^m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : 3 ≤ m
      · have q := ih h
        rw [Nat.pow_succ]
        omega
      · have e : m=2 := by omega
        subst m
        decide
  have lg := grows (9*4^j-3) (by omega)
  rw [size, upper_minus_three] at p
  omega

/-- The explicit loopless triangle violates the three-pin upper cap at every
upper subsequence, even as all one- and two-pin caps hold at the same order. -/
theorem upper_triangle_breaks_cap (j : Nat) :
    let k := 12*4^j
    let m := 9*4^j-4
    exponent k = m+4 ∧ (cap (k-3) k:Int)-1 < mass (m+4) (blueTriple m) := by
  let a := (4:Nat)^j
  let m := 9*a-4
  have g : 0 < a := Nat.pow_pos (by decide)
  have e : exponent (12*a)=9*a := upper_scale j
  refine ⟨by change exponent (12*a)=m+4; dsimp only [m]; omega, ?_⟩
  have capTop : cap (12*a-3) (12*a) ≤ 2^(9*a-3)+2 := upper_third_cap j
  have wedge := triple_exceeds_eighth m (by dsimp only [m]; omega)
  have shift : m+4 = 9*a-3+3 := by dsimp only [m]; omega
  have ratio : (2:Int)^(m+4) = (2:Int)^(9*a-3)*8 := by
    rw [shift]
    simp only [Int.pow_succ]
    omega
  rw [ratio] at wedge
  have cast : ((2^(9*a-3):Nat):Int) = (2:Int)^(9*a-3) := rfl
  change (cap (12*a-3) (12*a):Int)-1 < mass (m+4) (blueTriple m)
  omega

end Erdos77BinaryScale

#print axioms Erdos77BinaryScale.upper_minus_three
#print axioms Erdos77BinaryScale.upper_third_cap
#print axioms Erdos77BinaryScale.upper_triangle_breaks_cap
