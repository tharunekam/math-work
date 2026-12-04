import W19NestFirstWord
import W19CertificateSoundness

/-!
An arbitrary-length first-host constructor for the finite synchronous
three-pair model. The only cross-profile height condition says that
AB's first gap is the maximum of AC's entire first profile. In particular
the three lengths and all second profiles may differ.
-/

namespace W19NestFirst

open W19ClockTraps W19EventModel W19NestFirstGeometry W19NestFirstLayouts W19NestFirstWord

def Bounded (K : ℕ) (p : PairProfile) : Prop :=
  (∀ a, 1 ≤ p.first a ∧ p.first a ≤ K) ∧ (∀ a, 1 ≤ p.second a ∧ p.second a ≤ K)

def certificate (K : ℕ) (P : Profiles)
    (hab : Bounded K P.ab) (hac : Bounded K P.ac) (hbc : Bounded K P.bc)
    (hhost : P.ab.first 0 = wholeMax P.ac.first) : Certificate K P (nestWord P) where
  clocks := nestWord_clocks P
  ownerA := hostOwner .a _ P.ac.first P.ab.first (trace_A P) hac.1 hab.1 hhost
  ownerB := splitOwner .b _ P.bc.first P.ab.second (trace_B P) hbc.1 hab.2
  ownerC := splitOwner .c _ P.bc.second P.ac.second (trace_C P) hbc.2 hac.2

theorem sound (K : ℕ) (P : Profiles)
    (hab : Bounded K P.ab) (hac : Bounded K P.ac) (hbc : Bounded K P.bc)
    (hhost : P.ab.first 0 = wholeMax P.ac.first) :
    let cert := certificate K P hab hac hbc hhost
    Runs (terminalClocks P) zeroClocks (terminalClocks P) ∧
      OwnerGeometry cert.ownerA ∧ OwnerGeometry cert.ownerB ∧ OwnerGeometry cert.ownerC :=
  (certificate K P hab hac hbc hhost).sound

end W19NestFirst
