import IntervalPartition

namespace Erdos142Interval90.Boundary.Compact
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema

/-- The segment beginning at start is charged its geometric capacity. The other
early sites are charged their actual availability. The last segment uses its
ordinary interval capacity. -/
structure Test where
  cut : Nat
  start : Nat
  width : Nat
  allowance : Nat

def good (cap : Nat → Nat) (limit : Nat) (r : Test) : Bool :=
  decide (r.start+r.width ≤ r.cut ∧ r.cut ≤ 22 ∧
    r.allowance+cap r.width+cap (45-r.cut) ≤ limit)

def passes (r : Test) (left : Nat) : Bool :=
  decide (count (possible left) 0 r.start +
    count (possible left) (r.start+r.width) (r.cut-(r.start+r.width)) ≤ r.allowance)

theorem test_upper {s : Nat → Bool} {cs : List Nat} {limit : Nat}
    (known : CapsValid cs) (free : Free s 90) (r : Test)
    (sound : good (bound cs) limit r = true) (hit : passes r (mask s 0 45) = true) :
    count s 0 90 ≤ count s 0 45 + limit := by
  obtain ⟨fits,early,price⟩ := of_decide_eq_true sound
  have remainder := of_decide_eq_true hit
  let k := r.cut-(r.start+r.width)
  let last := 45-r.cut
  let avail := possible (mask s 0 45)
  let cap := bound cs
  have cover : [r.start,r.width,k,last].sum = 45 := by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    dsimp [k,last]
    omega
  have total := partition_total known free [r.start,r.width,k,last] cover
  change count s 0 90 ≤ count s 0 45 + budget cap avail 0 [r.start,r.width,k,last] at total
  simp only [budget,Nat.zero_add,Nat.add_zero] at total
  have first := Nat.min_le_right (cap r.start) (count avail 0 r.start)
  have middle := Nat.min_le_left (cap r.width) (count avail r.start r.width)
  have third := Nat.min_le_right (cap k) (count avail (r.start+r.width) k)
  have final := Nat.min_le_left (cap last) (count avail (r.start+r.width+k) last)
  change count avail 0 r.start + count avail (r.start+r.width) k ≤ r.allowance at remainder
  change r.allowance+cap r.width+cap last ≤ limit at price
  omega

theorem family_upper {s : Nat → Bool} {cs : List Nat} {limit : Nat}
    (known : CapsValid cs) (free : Free s 90) (tests : List Test)
    (valid : tests.all (good (bound cs) limit) = true)
    (applies : tests.any (fun r => passes r (mask s 0 45)) = true) :
    count s 0 90 ≤ count s 0 45 + limit := by
  obtain ⟨r,member,hit⟩ := List.any_eq_true.mp applies
  exact test_upper known free r (List.all_eq_true.mp valid r member) hit

end Erdos142Interval90.Boundary.Compact
