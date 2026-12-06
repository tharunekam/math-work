import MaskedPartition
import ProjectedBound

namespace Erdos142Interval90.MaskedTemplate
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.Boundary Erdos142Interval90.Boundary.ProjectedBound
open Erdos142Interval90.MaskedPartition Erdos142Interval90.TruthColumns

theorem projected {a k : Nat} (tile : Local 45 (packed a) k) : Upper a k := by
  intro u free permitted
  apply tile u free
  intro i inside on
  rw [packed, append_get]
  by_cases early : i < 22
  · simpa only [if_pos early] using permitted i early on
  · simp only [if_neg early, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega

abbrev Entry := Nat × Nat
def Certified (cap : Nat) (rows : List Entry) : Prop := ∀ r ∈ rows, Upper r.1 cap
def accepts (rows : List Entry) (a : Nat) : Bool :=
  rows.any (fun r => decide (a &&& r.1 = a))

theorem join {cap : Nat} {xs ys : List Entry} (left : Certified cap xs) (right : Certified cap ys) :
    Certified cap (xs ++ ys) := by
  intro r h
  rcases List.mem_append.mp h with l | r'
  · exact left r l
  · exact right r r'

theorem transfer_table {s : Nat → Bool} {cap : Nat} {rows : List Entry}
    (table : Certified cap rows) (free : Free s 90)
    (hit : accepts rows (allowed (mask s 0 45)) = true) :
    count s 0 90 ≤ count s 0 45 + cap := by
  obtain ⟨r, member, test⟩ := List.any_eq_true.mp hit
  exact transfer free (table r member) (of_decide_eq_true test)

end Erdos142Interval90.MaskedTemplate
