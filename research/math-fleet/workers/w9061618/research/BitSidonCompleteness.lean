prelude
import BitSidonCertificate

namespace DenseSidon.FiniteCertificate

open DenseSidon.Greedy

private theorem singleBit_testBit_iff (x t : Nat) :
    (singleBit x).testBit t = true ↔ t = x := by
  rw [singleBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  constructor
  · intro h
    exact (of_decide_eq_true h).symm
  · intro h
    exact decide_eq_true h.symm

/-- The point mask records exactly the entries of the input, even after a failed test. -/
theorem scan_point_bit_iff (xs : List Nat) (t : Nat) :
    (scan xs).points.testBit t = true ↔ t ∈ xs := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    change ((scan xs).points ||| singleBit x).testBit t = true ↔ t ∈ x :: xs
    rw [Nat.testBit_or, Bool.or_eq_true_iff, ih, singleBit_testBit_iff, List.mem_cons]
    exact or_comm

private theorem scan_row_bit_iff (x : Nat) (xs : List Nat) (t : Nat) :
    ((scan (x :: xs)).points <<< x).testBit t = true ↔
      t ∈ (x :: xs).map (fun y => x + y) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff]
  constructor
  · intro test
    obtain ⟨hle, hy⟩ := test
    have bound : x ≤ t := of_decide_eq_true hle
    exact List.mem_map.mpr ⟨t-x, (scan_point_bit_iff _ _).mp hy, by omega⟩
  · intro h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    subst t
    refine ⟨decide_eq_true (by omega), ?_⟩
    simpa only [show x+y-x=y by omega] using (scan_point_bit_iff _ _).mpr hy

/-- The sum mask includes the diagonal and records exactly the unordered pair sums. -/
theorem scan_sum_bit_iff (xs : List Nat) (t : Nat) :
    (scan xs).sums.testBit t = true ↔ t ∈ pairSums xs := by
  induction xs with
  | nil => simp [scan, pairSums]
  | cons x xs ih =>
    change ((((scan (x :: xs)).points <<< x) ||| (scan xs).sums).testBit t = true) ↔
      t ∈ ((x :: xs).map (fun y => x+y)) ++ pairSums xs
    simp only [Nat.testBit_or, Bool.or_eq_true_iff, scan_row_bit_iff, ih, List.mem_append]

private theorem scan_valid_of_nodup (xs : List Nat) :
    xs.Nodup → (pairSums xs).Nodup → (scan xs).valid = true := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro hn hs
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hn
    have hs' : (((x :: xs).map (fun y => x+y)) ++ pairSums xs).Nodup := hs
    obtain ⟨_, sums, disjoint⟩ := List.nodup_append.mp hs'
    have oldGood : (scan xs).valid = true := ih tail sums
    have absent : (scan xs).points.testBit x = false :=
      Bool.eq_false_iff.mpr (fun hit => fresh ((scan_point_bit_iff xs x).mp hit))
    have separate : (((scan (x :: xs)).points <<< x) &&& (scan xs).sums) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hr : ((scan (x :: xs)).points <<< x).testBit t with
      | false => exact Bool.false_and _
      | true =>
        have ht : t ∈ (x :: xs).map (fun y => x+y) := (scan_row_bit_iff x xs t).mp hr
        have noOld : (scan xs).sums.testBit t = false :=
          Bool.eq_false_iff.mpr (fun hit => disjoint t ht t ((scan_sum_bit_iff xs t).mp hit) rfl)
        exact (Bool.true_and _).trans noOld
    change ((scan xs).valid && (!((scan xs).points.testBit x) &&
      decide ((((scan (x :: xs)).points <<< x) &&& (scan xs).sums) = 0))) = true
    simp [oldGood, absent, separate]

/-- Distinct unordered pair sums suffice for acceptance. When the list is nonempty,
its first row already witnesses that the input itself contains no repeated points. -/
theorem scan_valid_of_pairSums_nodup (xs : List Nat) (hs : (pairSums xs).Nodup) :
    (scan xs).valid = true := by
  refine scan_valid_of_nodup xs ?_ hs
  cases xs with
  | nil => exact List.nodup_nil
  | cons x xs =>
    have whole : (((x :: xs).map (fun y => x+y)) ++ pairSums xs).Nodup := hs
    have row : ((x :: xs).map (fun y => x+y)).Nodup := (List.nodup_append.mp whole).1
    exact List.Pairwise.of_map (fun y => x+y)
      (fun _ _ ne e => ne (congrArg (fun u => x+u) e)) row

end DenseSidon.FiniteCertificate

#print axioms DenseSidon.FiniteCertificate.scan_point_bit_iff
#print axioms DenseSidon.FiniteCertificate.scan_sum_bit_iff
#print axioms DenseSidon.FiniteCertificate.scan_valid_of_pairSums_nodup
