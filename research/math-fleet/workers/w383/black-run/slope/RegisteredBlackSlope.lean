import FormalConjectures.Other.Rule30
import BlackSlopeAdaptive

namespace Rule30

theorem centerColumn_black_three_fifths_logarithmic (a s n : Nat) (hs : 0<s)
    (age : 2^(2*s+8)≤a) (run : ∀k<n, centerColumn (a+k)=true) :
    5*n+15*s≤3*a+12 :=
  Rule30BlackSlope.logarithmic state (fun _=>rfl) (fun _ _=>rfl) a s n hs age run

theorem centerColumn_black_three_fifths_every_saving (C : Nat) :
    ∃A, ∀a, A≤a → ∀n, (∀k<n, centerColumn (a+k)=true) → 5*n+C≤3*a :=
  Rule30BlackSlope.eventually_every_saving state (fun _=>rfl) (fun _ _=>rfl) C

end Rule30
#print axioms Rule30.centerColumn_black_three_fifths_logarithmic
#print axioms Rule30.centerColumn_black_three_fifths_every_saving
