import PackedWitness

namespace MathFleet.W104.Degree48Packed64509
open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000

-- Original residual witnesses: W104 sextic/degree48-binary.json, blob
-- d9c72a7a76ae1adf34bb4103b89daf93506b320b. This is a transfer, not new priority.
def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=
  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0

theorem model48 : packedPow 48 418991671015147 2 49 (2^48) = 2 := by decide +kernel

def points64509 : List Nat := [204706773371914, 204706773371915, 47056729199666, 47056729199667, 34890200752918, 34890200752919]
def inverse64509 : Nat → Nat := invAt [(1,1),(58788399118116,87760928150899),(58788399118117,186041877524471),(159301362669624,236697672050682),(159301362669625,234808234031060),(182061525053212,8378667997283),(182061525053213,70145765621868)]
theorem witness64509 : 6 ≤ diffUnif 48 1099494785023 := by
  have h : points64509.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 48 418991671015147 48 1099494785023 86868536460512 points64509 inverse64509
    (by decide) (by decide) model48 (by decide +kernel)
#print axioms witness64509

def points64510 : List Nat := [148652711632842, 148652711632843, 172160573001546, 172160573001547, 138963807857632, 138963807857633]
def inverse64510 : Nat → Nat := invAt [(1,1),(30402628423808,182492876759621),(30402628423809,19216064989720),(249551720752298,250896166852691),(249551720752299,243810249123602),(274130053444650,227580628128216),(274130053444651,136020393406884)]
theorem witness64510 : 6 ≤ diffUnif 48 4278189823 := by
  have h : points64510.toFinset.card = 6 := by decide +kernel
  rw [← h]
  exact canonical_lower_bound 48 418991671015147 48 4278189823 86868536460512 points64510 inverse64510
    (by decide) (by decide) model48 (by decide +kernel)
#print axioms witness64510

end MathFleet.W104.Degree48Packed64509
