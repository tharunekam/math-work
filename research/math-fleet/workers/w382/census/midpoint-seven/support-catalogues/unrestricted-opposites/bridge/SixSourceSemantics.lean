import SevenClass
import MidpointClass
import SixOppositeBase

namespace Erdos142Interval90.SixSiteBridge
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.SixSiteOpposites

/-- The six-point masks which have a complete catalogue of left halves. -/
def sources : List Nat :=
  [219, 311, 461, 571, 679, 791, 795, 797, 819, 822, 870, 917, 1133, 1181, 1191, 1205, 1325, 1337, 1351, 1355, 1358, 1385, 1457, 1590, 1635, 1638, 1644, 1733, 1740, 1829, 1834, 2103, 2265, 2277, 2331, 2403, 2439, 2443, 2451, 2457, 2505, 2506, 2587, 2589, 2631, 2638, 2643, 2650, 2674, 2701, 2702, 2710, 2764, 2858, 2865, 2968, 3130, 3155, 3174, 3178, 3211, 3241, 3267, 3270, 3274, 3276, 3349, 3363, 3397, 3468, 3480, 3591, 3621, 3626, 3633, 3668, 3729, 3736]

def covered (front : Nat) : Bool := sources.any (fun c => decide (c &&& front = c))

private theorem count_last (s : Nat → Bool) (i n : Nat) :
    count s i (n+1) = count s i n + (if s (i+n) then 1 else 0) := by
  induction n generalizing i with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih (i+1)]
    simp only [count]
    rw [show i+1+n=i+(n+1) by omega]
    omega

theorem count_range (s : Nat → Bool) (a n : Nat) :
    count s a n = (List.range n).countP (fun j => s (a+j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_last, List.range_succ, List.countP_append, List.countP_singleton, ih]

theorem excluded_of_alternatives {c : Nat} {words : List Nat}
    (alternatives : Alternatives c 21 words)
    (ready : ∀ w ∈ words, w < 2^45 ∧ ExcludesTwenty w)
    {s : Nat → Bool} (free : Free s 90) (selected : RightContains s c)
    (left : 21 ≤ count s 0 45) (right : 20 ≤ count s 45 45) : False := by
  obtain ⟨w, member, chosen⟩ := alternatives free selected left
  obtain ⟨small, banned⟩ := ready w member
  have known : Erdos142Interval90.SparseMidpoint.Known s 45 w := by
    intro i bit
    have fits : i < 45 := by
      by_contra outside
      have bound : w < 2^i := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      exact Bool.noConfusion ((Nat.testBit_lt_two_pow bound).symm.trans bit)
    exact ⟨fits, chosen i fits bit⟩
  have cap := banned s free known
  rw [count_range] at right
  omega

theorem contains_source {s : Nat → Bool} {m : Nat} (contains : RightContains s m)
    (ok : covered m = true) : ∃ c ∈ sources, RightContains s c := by
  obtain ⟨c, hc, checked⟩ := List.any_eq_true.mp ok
  have subset : c &&& m = c := of_decide_eq_true checked
  refine ⟨c, hc, ?_⟩
  intro j inside bit
  have same := congrArg (fun n : Nat => n.testBit j) subset
  have on : m.testBit j = true := by
    simpa only [Nat.testBit_and, bit, Bool.true_and] using same
  exact contains j inside on

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem seven_covered : SevenProjection.cores.all covered = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem eight_covered : MidpointEight.cores.all covered = true := by decide +kernel

theorem dense_front_contains {s : Nat → Bool} (free : Free s 90)
    (dense : 7 ≤ count s 45 12) : ∃ c ∈ sources, RightContains s c := by
  by_cases seven : count s 45 12 = 7
  · obtain ⟨c, member, on⟩ := SevenProjection.classify free seven
    exact contains_source on (List.all_eq_true.mp seven_covered c member)
  · obtain ⟨c, member, on⟩ := MidpointEight.classify free (by omega)
    exact contains_source on (List.all_eq_true.mp eight_covered c member)

#print axioms count_range
#print axioms excluded_of_alternatives
#print axioms contains_source
#print axioms dense_front_contains
end Erdos142Interval90.SixSiteBridge
