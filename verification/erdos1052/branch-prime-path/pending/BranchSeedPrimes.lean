import Mathlib.Data.Nat.Prime.Defs
import BranchTrialCertificate

namespace BranchSeedPrimes

private theorem prime_of_nondiv (n bound : Nat) (hn : 2 ≤ n)
    (hb : Nat.sqrt n < bound)
    (h : ∀ d, 2 ≤ d → d < bound → n % d ≠ 0) : Nat.Prime n := by
  apply Nat.prime_def_le_sqrt.mpr
  exact ⟨hn, fun d hd hle dvd => h d hd (Nat.lt_of_le_of_lt hle hb) (Nat.mod_eq_zero_of_dvd dvd)⟩

theorem prime_183593 : Nat.Prime 183593 :=
  prime_of_nondiv 183593 514 (by decide) (by decide +kernel) BranchTrialCertificate.nondiv_183593

theorem prime_7343719 : Nat.Prime 7343719 :=
  prime_of_nondiv 7343719 4098 (by decide) (by decide +kernel) BranchTrialCertificate.nondiv_7343719

theorem prime_308436197 : Nat.Prime 308436197 :=
  prime_of_nondiv 308436197 32770 (by decide) (by decide +kernel) BranchTrialCertificate.nondiv_308436197

theorem prime_146198757377 : Nat.Prime 146198757377 :=
  prime_of_nondiv 146198757377 524290 (by decide) (by decide +kernel) BranchTrialCertificate.nondiv_146198757377

end BranchSeedPrimes
