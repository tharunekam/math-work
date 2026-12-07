import SharpFibre
import PhysicalChoices

namespace Erdos142Interval90.MidpointEight
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.TruthColumns

def cores : List Nat := [951, 1767, 1847, 1851, 1895, 1902, 2523, 2875, 2931, 2967, 2971, 2973, 3303, 3309, 3387, 3435, 3485, 3513, 3527, 3531, 3533, 3534, 3639, 3643, 3687, 3694, 3699, 3702, 3741, 3783, 3790, 3804]

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem table : (List.range 4096).all (fun m =>
    !PackedFree.check 12 m || decide (count m.testBit 0 12 < 8) || decide (m ∈ cores)) = true := by
  decide +kernel

theorem classify {s : Nat → Bool} (free : Free s 90) (dense : 8 ≤ count s 45 12) :
    ∃ c ∈ cores, RightContains s c := by
  let m := mask s 45 12
  have small : m < 2^12 := mask_bounded s 45 12
  have present (j : Nat) (early : j < 12) : m.testBit j = s (45+j) :=
    mask_testBit s 45 12 j early
  have localFree : Free m.testBit 12 := by
    intro a d pos room h0 h1 h2 h3
    have atSite (j : Nat) (inside : j < 12) (on : m.testBit j = true) : s (45+j) = true :=
      (present j inside).symm.trans on
    apply free (45+a) d pos (by omega) (atSite a (by omega) h0)
    · simpa only [Nat.add_assoc] using atSite (a+d) (by omega) h1
    · simpa only [Nat.add_assoc] using atSite (a+2*d) (by omega) h2
    · simpa only [Nat.add_assoc] using atSite (a+3*d) room h3
  have test := List.all_eq_true.mp table m (List.mem_range.mpr small)
  have pass := PackedFree.check_of_free small localFree
  have total : count s 45 12 = count m.testBit 0 12 :=
    SharpFibre.count_of_mask (s := s) (start := 45) (width := 12) (word := m) rfl
  have enough : ¬count m.testBit 0 12 < 8 := by omega
  have mem : m ∈ cores := by simpa [pass, enough] using test
  refine ⟨m, mem, ?_⟩
  intro j _ on
  by_cases early : j < 12
  · exact (present j early).symm.trans on
  · have bound : m < 2^j := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    exact False.elim (Bool.noConfusion ((Nat.testBit_lt_two_pow bound).symm.trans on))

theorem seven_of_exclusions
    (excluded : ∀ c ∈ cores, ∀ s : Nat → Bool, Free s 90 → RightContains s c →
      20 ≤ count s 0 45 → 20 ≤ count s 45 45 → False)
    {s : Nat → Bool} (free : Free s 90) (left : 20 ≤ count s 0 45)
    (right : 20 ≤ count s 45 45) : count s 45 12 ≤ 7 := by
  by_contra h
  obtain ⟨c,member,contains⟩ := classify free (by omega)
  exact excluded c member s free contains left right

#print axioms classify
#print axioms seven_of_exclusions
end Erdos142Interval90.MidpointEight
