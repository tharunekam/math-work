import CappedSearch
import CatalogueCNF
import WindowBound90

namespace Erdos142Interval90.CatalogueCNF

open FourTermInterval FourTermInterval.Capped Std.Sat

/-- An upper bound on an interval forces a lower bound on its preceding prefix. -/
theorem capacity_clause {cs : List Nat} (known : CapsValid cs)
    {s : Nat → Bool} {width : Nat} (free : Free s width)
    (start length k : Nat) (inside : start + length ≤ width) :
    holds s [(cutoff (start + length) k, false),
      (cutoff start (k - bound cs length), true)] = true := by
  have segment := bound_sound known free start length inside
  have counts : count s 0 (start + length) =
      count s 0 start + count s start length := by
    simpa only [Nat.zero_add] using count_append s 0 start length
  by_cases enough : k ≤ count s 0 (start + length)
  · have before : k - bound cs length ≤ count s 0 start := by
      omega
    simp [holds, cutoff_value, prefix_count, enough, before]
  · simp [holds, cutoff_value, prefix_count, enough]

/-- Every nontrivial normalized capacity clause is satisfied by the original selection. -/
theorem normalized_capacity_clause {cs : List Nat} (known : CapsValid cs)
    {s : Nat → Bool} {width : Nat} (free : Free s width)
    (start length k : Nat) (inside : start + length ≤ width)
    {clause : CNF.Clause Atom}
    (same : normalize [(cutoff (start + length) k, false),
      (cutoff start (k - bound cs length), true)] = some clause) :
    clause.eval (atomValue s) = true :=
  normalize_sound same (capacity_clause known free start length k inside)

end Erdos142Interval90.CatalogueCNF
