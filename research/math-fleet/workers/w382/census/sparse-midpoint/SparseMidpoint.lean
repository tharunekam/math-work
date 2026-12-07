import SparseHalfCandidates
import SparseCrossPart000
import SparseCrossPart001
import SparseCrossPart002
import SparseCrossPart003
import SparseCrossPart004
import SparseCrossPart005
import SparseCrossPart006
import SparseCrossPart007
import SparseCrossPart008
import SparseCrossPart009
import SparseCrossPart010
import SparseCrossPart011
import SparseCrossPart012
import SparseCrossPart013
import SparseCrossPart100
import SparseCrossPart101
import SparseCrossPart102
import SparseCrossPart103
import SparseCrossPart104
import SparseCrossPart105
import SparseCrossPart106
import SparseCrossPart107
import SparseCrossPart108
import SparseCrossPart109
import SparseCrossPart110
import SparseCrossPart111
import SparseCrossPart112
import SparseCrossPart113
import SparseCrossPart114
import SparseCrossPart115

namespace Erdos142Interval90.SparseMidpoint

private theorem crossedBound0 : Refuted 1061501865445401021196009472 [] :=
  (reject_fork (j := 33) (by decide) (reject_fork (j := 36) (by decide) (reject_fork (j := 41) (by decide) (reject_fork (j := 42) (by decide) excludes000 excludes001) (reject_fork (j := 42) (by decide) excludes002 excludes003)) (reject_fork (j := 39) (by decide) (reject_fork (j := 41) (by decide) excludes004 excludes005) (reject_fork (j := 1) (by decide) excludes006 excludes007))) (reject_fork (j := 36) (by decide) (reject_fork (j := 42) (by decide) (reject_fork (j := 39) (by decide) excludes008 excludes009) excludes010) (reject_fork (j := 39) (by decide) (reject_fork (j := 42) (by decide) excludes011 excludes012) excludes013)))

private theorem crossedBound1 : Refuted 1149720952365373055861522432 [] :=
  (reject_fork (j := 32) (by decide) (reject_fork (j := 40) (by decide) (reject_fork (j := 39) (by decide) (reject_fork (j := 38) (by decide) excludes100 excludes101) (reject_fork (j := 33) (by decide) excludes102 excludes103)) (reject_fork (j := 39) (by decide) (reject_fork (j := 31) (by decide) excludes104 excludes105) (reject_fork (j := 33) (by decide) excludes106 excludes107))) (reject_fork (j := 20) (by decide) (reject_fork (j := 39) (by decide) (reject_fork (j := 44) (by decide) excludes108 excludes109) (reject_fork (j := 44) (by decide) excludes110 excludes111)) (reject_fork (j := 39) (by decide) (reject_fork (j := 33) (by decide) excludes112 excludes113) (reject_fork (j := 33) (by decide) excludes114 excludes115))))

theorem sparse_right_half {s : Nat → Bool} (free : Free s 90)
    (large : 21 ≤ (List.range 45).countP (fun i => s (45+i)))
    (sparse : (List.range 12).countP (fun i => s (45+i)) ≤ 2) :
    (List.range 90).countP s ≤ 38 := by
  have half := sparse_half_candidates (free_offset free 45 45 (by decide)) large sparse
  by_contra tooBig
  have enough : 39 ≤ (List.range 90).countP s := by omega
  rcases half with first | second
  · exact crossedBound0 s free enough (known_offset (a := 45) first (by decide)) (by simp)
  · exact crossedBound1 s free enough (known_offset (a := 45) second (by decide)) (by simp)

theorem sharpWitness0 : Free (1061501865445401124574757559 : Nat).testBit 90 ∧
      (List.range 90).countP (1061501865445401124574757559 : Nat).testBit = 38 ∧
      (List.range 45).countP (fun i => (1061501865445401124574757559 : Nat).testBit (45+i)) = 21 ∧
      (List.range 12).countP (fun i => (1061501865445401124574757559 : Nat).testBit (45+i)) = 2 := by
  exact ⟨free_of_clean (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem sharpWitness1 : Free (1149720952365373056092584119 : Nat).testBit 90 ∧
      (List.range 90).countP (1149720952365373056092584119 : Nat).testBit = 38 ∧
      (List.range 45).countP (fun i => (1149720952365373056092584119 : Nat).testBit (45+i)) = 21 ∧
      (List.range 12).countP (fun i => (1149720952365373056092584119 : Nat).testBit (45+i)) = 2 := by
  exact ⟨free_of_clean (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms sharpWitness0
#print axioms sharpWitness1
#print axioms sparse_right_half
end Erdos142Interval90.SparseMidpoint
