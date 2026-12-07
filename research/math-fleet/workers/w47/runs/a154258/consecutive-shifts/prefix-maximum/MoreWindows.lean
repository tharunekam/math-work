module
prelude
public import ExplicitWindows
@[expose] public section
namespace SunA154258.ConsecutiveShifts.MoreWindows
open SunA154258.ConsecutiveShifts.Windows

def oddPrimeTrial (p : Nat) : Bool :=
  3 ≤ p && p % 2 == 1 && (List.range (p-2)).all (fun i => p%(i+2) != 0)

theorem prime_test_sound (p : Nat) (test : oddPrimeTrial p = true) :
    3 ≤ p ∧ p%2=1 ∧ ∀ d, 2 ≤ d → d < p → ¬d ∣ p := by
  simp only [oddPrimeTrial,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at test
  refine ⟨test.1.1,test.1.2,?_⟩
  intro d dmin dmax hd
  have eq := (List.all_eq_true.mp test.2) (d-2) (List.mem_range.mpr (by omega))
  have dd : d-2+2=d := by omega
  rw [dd,Nat.mod_eq_zero_of_dvd hd] at eq
  contradiction

private def examples55 : Array Witness := #[⟨0,2,2⟩,⟨0,3,2⟩,⟨0,4,2⟩,⟨0,2,3⟩,⟨0,5,2⟩,⟨0,4,3⟩,⟨6,2,2⟩,⟨0,6,2⟩,⟨0,2,4⟩,⟨0,3,4⟩,⟨0,4,4⟩,⟨6,4,3⟩,⟨0,7,2⟩,⟨6,6,2⟩,⟨6,2,4⟩,⟨0,7,3⟩,⟨6,4,4⟩,⟨12,4,3⟩,⟨6,7,2⟩,⟨12,6,2⟩,⟨0,8,2⟩,⟨6,7,3⟩,⟨12,4,4⟩,⟨0,8,3⟩,⟨0,2,5⟩,⟨0,3,5⟩,⟨0,4,5⟩,⟨12,7,3⟩,⟨0,8,4⟩,⟨6,8,3⟩,⟨6,2,5⟩,⟨0,6,5⟩,⟨6,4,5⟩,⟨0,9,2⟩,⟨6,8,4⟩,⟨12,8,3⟩,⟨0,7,5⟩,⟨6,6,5⟩,⟨12,4,5⟩,⟨6,9,2⟩,⟨12,8,4⟩,⟨0,9,4⟩,⟨6,7,5⟩,⟨12,6,5⟩,⟨0,8,5⟩,⟨12,9,2⟩,⟨26,8,2⟩,⟨6,9,4⟩,⟨12,7,5⟩,⟨26,8,3⟩,⟨6,8,5⟩,⟨26,3,5⟩,⟨26,4,5⟩,⟨12,9,4⟩,⟨0,10,2⟩]
private theorem verified55 : ∀ j : Fin 55,
    let w := examples55[j.val]!
    eligible w = true ∧ w.offset ∈ [0,6,12,26] ∧ total w = 2+j.val := by decide +kernel

theorem translated55 (a : Nat) (j : Fin 55) : covers [0,6,12,26] a (a+(2+j.val)) := by
  obtain ⟨he,ho,hv⟩ := verified55 j
  exact from_witness (examples55[j.val]!) he ho hv

theorem actual55 (j : Fin 55) : covers [0,6,12,26] 5 (7+j.val) := by
  have e : 5+(2+j.val) = 7+j.val := by omega
  rw [←e]
  exact translated55 5 j

#print axioms actual55
private def examples54 : Array Witness := #[⟨0,3,2⟩,⟨0,4,2⟩,⟨0,2,3⟩,⟨0,5,2⟩,⟨0,4,3⟩,⟨6,2,2⟩,⟨0,6,2⟩,⟨0,2,4⟩,⟨0,3,4⟩,⟨0,4,4⟩,⟨6,4,3⟩,⟨0,7,2⟩,⟨6,6,2⟩,⟨6,2,4⟩,⟨0,7,3⟩,⟨6,4,4⟩,⟨12,4,3⟩,⟨6,7,2⟩,⟨12,6,2⟩,⟨0,8,2⟩,⟨6,7,3⟩,⟨12,4,4⟩,⟨0,8,3⟩,⟨0,2,5⟩,⟨0,3,5⟩,⟨0,4,5⟩,⟨12,7,3⟩,⟨0,8,4⟩,⟨6,8,3⟩,⟨6,2,5⟩,⟨0,6,5⟩,⟨6,4,5⟩,⟨0,9,2⟩,⟨6,8,4⟩,⟨12,8,3⟩,⟨0,7,5⟩,⟨6,6,5⟩,⟨12,4,5⟩,⟨6,9,2⟩,⟨12,8,4⟩,⟨0,9,4⟩,⟨6,7,5⟩,⟨12,6,5⟩,⟨0,8,5⟩,⟨12,9,2⟩,⟨26,8,2⟩,⟨6,9,4⟩,⟨12,7,5⟩,⟨26,8,3⟩,⟨6,8,5⟩,⟨26,3,5⟩,⟨26,4,5⟩,⟨12,9,4⟩,⟨0,10,2⟩]
private theorem verified54 : ∀ j : Fin 54,
    let w := examples54[j.val]!
    eligible w = true ∧ w.offset ∈ [0,6,12,26] ∧ total w = 3+j.val := by decide +kernel

theorem translated54 (a : Nat) (j : Fin 54) : covers [0,6,12,26] a (a+(3+j.val)) := by
  obtain ⟨he,ho,hv⟩ := verified54 j
  exact from_witness (examples54[j.val]!) he ho hv

theorem actual54 (j : Fin 54) : covers [0,6,12,26] 5 (8+j.val) := by
  have e : 5+(3+j.val) = 8+j.val := by omega
  rw [←e]
  exact translated54 5 j

#print axioms actual54
private def examples86 : Array Witness := #[⟨0,2,2⟩,⟨0,3,2⟩,⟨0,4,2⟩,⟨0,2,3⟩,⟨0,5,2⟩,⟨0,4,3⟩,⟨6,2,2⟩,⟨0,6,2⟩,⟨0,2,4⟩,⟨0,3,4⟩,⟨0,4,4⟩,⟨6,4,3⟩,⟨0,7,2⟩,⟨6,6,2⟩,⟨6,2,4⟩,⟨0,7,3⟩,⟨6,4,4⟩,⟨12,4,3⟩,⟨6,7,2⟩,⟨12,6,2⟩,⟨0,8,2⟩,⟨6,7,3⟩,⟨12,4,4⟩,⟨0,8,3⟩,⟨0,2,5⟩,⟨0,3,5⟩,⟨0,4,5⟩,⟨12,7,3⟩,⟨0,8,4⟩,⟨6,8,3⟩,⟨6,2,5⟩,⟨0,6,5⟩,⟨6,4,5⟩,⟨0,9,2⟩,⟨6,8,4⟩,⟨12,8,3⟩,⟨0,7,5⟩,⟨6,6,5⟩,⟨12,4,5⟩,⟨6,9,2⟩,⟨12,8,4⟩,⟨0,9,4⟩,⟨6,7,5⟩,⟨12,6,5⟩,⟨0,8,5⟩,⟨12,9,2⟩,⟨46,2,2⟩,⟨6,9,4⟩,⟨12,7,5⟩,⟨46,2,3⟩,⟨6,8,5⟩,⟨46,4,3⟩,⟨52,2,2⟩,⟨12,9,4⟩,⟨0,10,2⟩,⟨52,2,3⟩,⟨12,8,5⟩,⟨0,10,3⟩,⟨46,7,2⟩,⟨52,6,2⟩,⟨6,10,2⟩,⟨52,3,4⟩,⟨0,10,4⟩,⟨0,2,6⟩,⟨52,7,2⟩,⟨0,4,6⟩,⟨12,10,2⟩,⟨0,5,6⟩,⟨6,10,4⟩,⟨6,2,6⟩,⟨46,2,5⟩,⟨6,4,6⟩,⟨52,8,2⟩,⟨6,5,6⟩,⟨12,10,4⟩,⟨0,7,6⟩,⟨52,2,5⟩,⟨12,4,6⟩,⟨0,10,5⟩,⟨12,5,6⟩,⟨52,8,4⟩,⟨6,7,6⟩,⟨46,7,5⟩,⟨0,8,6⟩,⟨6,10,5⟩,⟨52,9,2⟩]
private theorem verified86 : ∀ j : Fin 86,
    let w := examples86[j.val]!
    eligible w = true ∧ w.offset ∈ [0,6,12,46,52] ∧ total w = 2+j.val := by decide +kernel

theorem translated86 (a : Nat) (j : Fin 86) : covers [0,6,12,46,52] a (a+(2+j.val)) := by
  obtain ⟨he,ho,hv⟩ := verified86 j
  exact from_witness (examples86[j.val]!) he ho hv

theorem actual86 (j : Fin 86) : covers [0,6,12,46,52] 7 (9+j.val) := by
  have e : 7+(2+j.val) = 9+j.val := by omega
  rw [←e]
  exact translated86 7 j

#print axioms actual86
private def examples85 : Array Witness := #[⟨0,3,2⟩,⟨0,4,2⟩,⟨0,2,3⟩,⟨0,5,2⟩,⟨0,4,3⟩,⟨6,2,2⟩,⟨0,6,2⟩,⟨0,2,4⟩,⟨0,3,4⟩,⟨0,4,4⟩,⟨6,4,3⟩,⟨0,7,2⟩,⟨6,6,2⟩,⟨6,2,4⟩,⟨0,7,3⟩,⟨6,4,4⟩,⟨12,4,3⟩,⟨6,7,2⟩,⟨12,6,2⟩,⟨0,8,2⟩,⟨6,7,3⟩,⟨12,4,4⟩,⟨0,8,3⟩,⟨0,2,5⟩,⟨0,3,5⟩,⟨0,4,5⟩,⟨12,7,3⟩,⟨0,8,4⟩,⟨6,8,3⟩,⟨6,2,5⟩,⟨0,6,5⟩,⟨6,4,5⟩,⟨0,9,2⟩,⟨6,8,4⟩,⟨12,8,3⟩,⟨0,7,5⟩,⟨6,6,5⟩,⟨12,4,5⟩,⟨6,9,2⟩,⟨12,8,4⟩,⟨0,9,4⟩,⟨6,7,5⟩,⟨12,6,5⟩,⟨0,8,5⟩,⟨12,9,2⟩,⟨46,2,2⟩,⟨6,9,4⟩,⟨12,7,5⟩,⟨46,2,3⟩,⟨6,8,5⟩,⟨46,4,3⟩,⟨52,2,2⟩,⟨12,9,4⟩,⟨0,10,2⟩,⟨52,2,3⟩,⟨12,8,5⟩,⟨0,10,3⟩,⟨46,7,2⟩,⟨52,6,2⟩,⟨6,10,2⟩,⟨52,3,4⟩,⟨0,10,4⟩,⟨0,2,6⟩,⟨52,7,2⟩,⟨0,4,6⟩,⟨12,10,2⟩,⟨0,5,6⟩,⟨6,10,4⟩,⟨6,2,6⟩,⟨46,2,5⟩,⟨6,4,6⟩,⟨52,8,2⟩,⟨6,5,6⟩,⟨12,10,4⟩,⟨0,7,6⟩,⟨52,2,5⟩,⟨12,4,6⟩,⟨0,10,5⟩,⟨12,5,6⟩,⟨52,8,4⟩,⟨6,7,6⟩,⟨46,7,5⟩,⟨0,8,6⟩,⟨6,10,5⟩,⟨52,9,2⟩]
private theorem verified85 : ∀ j : Fin 85,
    let w := examples85[j.val]!
    eligible w = true ∧ w.offset ∈ [0,6,12,46,52] ∧ total w = 3+j.val := by decide +kernel

theorem translated85 (a : Nat) (j : Fin 85) : covers [0,6,12,46,52] a (a+(3+j.val)) := by
  obtain ⟨he,ho,hv⟩ := verified85 j
  exact from_witness (examples85[j.val]!) he ho hv

theorem actual85 (j : Fin 85) : covers [0,6,12,46,52] 7 (10+j.val) := by
  have e : 7+(3+j.val) = 10+j.val := by omega
  rw [←e]
  exact translated85 7 j

#print axioms actual85
theorem two_prime_lists : ([5,11,17,31] : List Nat).all oddPrimeTrial = true ∧
    ([7,13,19,53,59] : List Nat).all oddPrimeTrial = true := by decide +kernel

#print axioms two_prime_lists
end SunA154258.ConsecutiveShifts.MoreWindows
