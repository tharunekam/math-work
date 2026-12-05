module
prelude
public import Init

@[expose] public section
namespace Erdos41.FloorTripleDifference

private theorem divide_sum (B : Nat) (xs : List Nat) :
    xs.sum=B*(xs.map (fun x => x/B)).sum+(xs.map (fun x => x%B)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have law := Nat.mod_add_div a B
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

private theorem bound_remainders (B : Nat) (pos : 0<B) (xs : List Nat)
    (len : xs.length≤3) : (xs.map (fun x => x%B)).sum<3*B := by
  cases xs with
  | nil => simp; omega
  | cons a xs =>
    have ha := Nat.mod_lt a pos
    cases xs with
    | nil => simp; omega
    | cons b xs =>
      have hb := Nat.mod_lt b pos
      cases xs with
      | nil => simp; omega
      | cons c xs =>
        have hc := Nat.mod_lt c pos
        cases xs with
        | nil => simp; omega
        | cons d rest => simp at len

/-- Any collision between at most three equal-denominator rounded numbers
on either side has an unrounded numerator difference of magnitude <3B. -/
theorem small (B : Nat) (pos : 0<B) (xs ys : List Nat)
    (lx : xs.length≤3) (ly : ys.length≤3)
    (rounded : (xs.map (fun x => x/B)).sum=(ys.map (fun x => x/B)).sum) :
    ((xs.sum:Int)-(ys.sum:Int)).natAbs<3*B := by
  have x := divide_sum B xs
  have y := divide_sum B ys
  rw [rounded] at x
  have bx := bound_remainders B pos xs lx
  have bys := bound_remainders B pos ys ly
  by_cases comp : (xs.sum:Int)-(ys.sum:Int)≥0
  · have positiveAbs := Int.natAbs_of_nonneg comp
    omega
  · have opp : 0≤-((xs.sum:Int)-(ys.sum:Int)) := by omega
    have h := Int.natAbs_of_nonneg opp
    rw [Int.natAbs_neg] at h
    omega

end Erdos41.FloorTripleDifference
#print axioms Erdos41.FloorTripleDifference.small
