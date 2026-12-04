import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KasamiConverse
import FleetResearch.W23.A401119.Kasami256
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem kasami_nonadmissible_of_eight_dvd {n k : ℕ} (hn : n ≠ 0) (hd : 8 ∣ n)
    (hu : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1) :
    diffUnif n (kasamiExponent k) ≠ 4 :=
  kasami_nonadmissible_of_eight_dvd_of_witness hn hd hu six_le_diffUnif_eight_thirteen

end MathFleet.W23.A401119
