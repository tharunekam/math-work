module
prelude
public import DuplicateScan
import Init.Omega

@[expose] public section
namespace A154258.DuplicateProfiles
open A154258.SquareProgression

theorem scan_all {m r T : Nat} {qs : List Nat}
    (hT : 0 < T) (h₃ : 3 ∣ T) (ret : residues m T = residues m 0)
    (ok : scan m r qs T (window m 0) = true) (k : Nat) :
    badShift m r (shift 11 k) qs = true ∧
    (k%3=1 → badShift m r (shift 9 k) qs = true) := by
  have tab := scan_sound T 0 ok (k%T) (Nat.mod_lt k hT)
  have testok := test_sound (by simpa only [Nat.zero_add] using tab)
  constructor
  · rw [period_bad ret]
    exact testok.1
  · intro hk
    rw [period_bad ret]
    exact testok.2 (by rwa [Nat.mod_mod_of_dvd k h₃])

def evenMod := 5193801690
def evenResidue := 4217622774
def evenQs : List Nat := [2,3,5,7,11,31,41,61]
def oddMod := 78265218570
def oddResidue := 62072857311
def oddQs : List Nat := [2,3,5,7,11,23,31,41,61]

end A154258.DuplicateProfiles
#print axioms A154258.DuplicateProfiles.scan_all
