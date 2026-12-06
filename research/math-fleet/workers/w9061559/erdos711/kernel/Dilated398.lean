import Dilation
import Hall398

namespace Erdos711Finite

private abbrev baseOffset : Nat := 2318826704869794797162959639444343397473628

/-- A tuple restricts to the first s divisors without changing the interval. -/
theorem restrict_rows {s n m L : Nat} (hs : s ≤ n) :
    HasTuple n m L → HasTuple s m L := by
  rintro ⟨a, inj, rows⟩
  let ix (i : Fin s) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩
  refine ⟨fun i => a (ix i), ?_, fun i => rows (ix i)⟩
  intro i j eq
  exact Fin.ext (congrArg (fun z : Fin n => z.val) (inj eq))

/-- The exhibited offset forces this lower bound at every order n ≥ 398. -/
theorem dilated_398 (n L : Nat) (large : 398 ≤ n)
    (h : HasTuple n ((n / 398) * baseOffset) L) :
    1488 * (n / 398) + 1 ≤ L := by
  let k := n / 398
  have positive : 0 < k := by dsimp [k]; omega
  have inside : k * 398 ≤ n := Nat.div_mul_le_self n 398
  have base : ¬ HasTuple 398 baseOffset 1488 := WindowCertificate.Case398.no_tuple
  have obstruct := dilate_obstruction positive base
  apply Nat.le_of_not_gt
  intro small
  have width : L ≤ k * 1488 := by change L ≤ (n / 398) * 1488; omega
  obtain ⟨a,inj,rows⟩ := restrict_rows inside h
  apply obstruct
  refine ⟨a,inj,?_⟩
  intro i
  obtain ⟨lo,hi,dvd⟩ := rows i
  exact ⟨lo,Nat.lt_of_lt_of_le hi (Nat.add_le_add_left width _),dvd⟩

#print axioms dilated_398
end Erdos711Finite
