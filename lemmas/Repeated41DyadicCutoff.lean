import Repeated41DyadicBlocks00
import Repeated41DyadicBlocks01
import Repeated41DyadicBlocks02
import Repeated41DyadicBlocks03
import Repeated41DyadicBlocks04
import Repeated41DyadicBlocks05
import Repeated41DyadicBlocks06
import Repeated41DyadicBlocks07
import Repeated41DyadicBlocks08
import Repeated41DyadicBlocks09
import Repeated41DyadicBlocks10

/-! Exact binary-exponent cutoffs for the two-forest allocation of ten forced primes. -/
namespace Repeated41DyadicCutoff

private theorem allBlocks : ∀ q : Nat, q < 22 → checkedBlock q = true
  | 0, _ => block0
  | 1, _ => block1
  | 2, _ => block2
  | 3, _ => block3
  | 4, _ => block4
  | 5, _ => block5
  | 6, _ => block6
  | 7, _ => block7
  | 8, _ => block8
  | 9, _ => block9
  | 10, _ => block10
  | 11, _ => block11
  | 12, _ => block12
  | 13, _ => block13
  | 14, _ => block14
  | 15, _ => block15
  | 16, _ => block16
  | 17, _ => block17
  | 18, _ => block18
  | 19, _ => block19
  | 20, _ => block20
  | 21, _ => block21
  | n+22, h => by omega

private theorem tests {d : Nat} (hd : d < 679) : test d = true := by
  have h := List.all_eq_true.mp (allBlocks (d/32) (by omega)) (d%32) (List.mem_range.mpr (by omega))
  have idx : 32*(d/32)+d%32 = d := by omega
  simpa only [idx] using h

set_option exponentiation.threshold 5000 in
private theorem cutoff_row {d b a : Nat} {R : Row} (hr : R ∈ rows)
    (lo : 41^d*R.ln < 2^b*R.ld) (hi : 2^b*R.rn < 2*41^d*R.rd)
    (charge : b-1+R.charge ≤ a) (residue : a%4=2) : 674 ≤ d ∧ 3642 ≤ a := by
  obtain ⟨hL,hR,hc⟩ := row_bounds hr
  have small : 41^d < 2^b := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (41^d) hL) lo)
  have large : 2^b < 2*41^d := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2^b) hR) hi)
  by_cases dsmall : d < 679
  · have ok := tests dsmall
    change (decide (2^(floorGuess d) ≤ 41^d ∧ 41^d < 2^(floorGuess d+1)) &&
      rows.all (fun r => decide (41^d*r.ln < 2^(floorGuess d+1)*r.ld →
        2^(floorGuess d+1)*r.rn < 2*41^d*r.rd → 674 ≤ d ∧ 3639 ≤ floorGuess d+1-1+r.charge))) = true at ok
    obtain ⟨bracket,all⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lower,upper⟩ := of_decide_eq_true bracket
    have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_le_of_lt lower small)
    have h2 : 2^b < 2^(floorGuess d+1+1) := calc
      2^b < 2*41^d := large
      _ < 2*2^(floorGuess d+1) := Nat.mul_lt_mul_of_pos_left upper (by decide)
      _ = _ := by rw [Nat.pow_succ 2 (floorGuess d+1),Nat.mul_comm]
    have h3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    have hb : b = floorGuess d+1 := by omega
    subst b
    have pass := of_decide_eq_true (List.all_eq_true.mp all R hr)
    obtain ⟨hd,ha⟩ := pass lo hi
    exact ⟨hd, by omega⟩
  · have start : 2^3637 ≤ 41^679 := by decide +kernel
    have m : 41^679 ≤ 41^d := Nat.pow_le_pow_right (by decide) (by omega)
    have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_le_of_lt (Nat.le_trans start m) small)
    exact ⟨by omega, by omega⟩

/-- Every admissible allocation of the ten fixed primes forces both cutoffs. -/
theorem cutoff (g7 g163 g3361 g8191 : Bool) {D b a : Nat}
    (lo : 41^D * numerator (left g7 g163 g3361 g8191) <
      2^b * (left g7 g163 g3361 g8191).prod)
    (hi : 2^b * numerator (right g7 g163 g3361 g8191) <
      2 * 41^D * (right g7 g163 g3361 g8191).prod)
    (charge : b - 1 + bits (right g7 g163 g3361 g8191) ≤ a)
    (residue : a % 4 = 2) : 674 ≤ D ∧ 3642 ≤ a :=
  cutoff_row (row_mem g7 g163 g3361 g8191) lo hi charge residue

/-- Both minima in this arithmetic relaxation are attained by one allocation. -/
theorem attaining :
    41^674 * numerator (left false true false false) < 2^3611 * (left false true false false).prod ∧
    2^3611 * numerator (right false true false false) < 2 * 41^674 * (right false true false false).prod ∧
    bits (right false true false false) = 29 ∧
    3611 - 1 + bits (right false true false false) ≤ 3642 ∧ 3642%4=2 := by decide +kernel

end Repeated41DyadicCutoff

#print axioms Repeated41DyadicCutoff.cutoff
#print axioms Repeated41DyadicCutoff.attaining
