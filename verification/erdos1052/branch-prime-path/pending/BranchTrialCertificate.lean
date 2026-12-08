import Init

namespace BranchTrialCertificate

def block (n lo : Nat) : Nat → Bool
  | 0 => n % lo != 0
  | h+1 => block n lo h && block n (lo + 2^h) h

theorem block_sound (h n lo d : Nat) (hg : block n lo h = true)
    (hl : lo ≤ d) (hu : d < lo + 2^h) : n % d ≠ 0 := by
  induction h generalizing lo with
  | zero =>
    simp at hu
    have he : d = lo := by omega
    subst d
    simpa [block] using hg
  | succ h ih =>
    simp only [block, Bool.and_eq_true] at hg
    rw [Nat.pow_succ] at hu
    by_cases hc : d < lo + 2^h
    · exact ih lo hg.1 hl hc
    · exact ih (lo + 2^h) hg.2 (by omega) (by omega)

theorem nondiv_183593 (d : Nat) (hl : 2 ≤ d) (hu : d < 514) : 183593 % d ≠ 0 := by
  apply block_sound 9 183593 2 d ?_ hl hu
  decide +kernel

theorem nondiv_7343719 (d : Nat) (hl : 2 ≤ d) (hu : d < 4098) : 7343719 % d ≠ 0 := by
  apply block_sound 12 7343719 2 d ?_ hl hu
  decide +kernel

theorem nondiv_308436197 (d : Nat) (hl : 2 ≤ d) (hu : d < 32770) : 308436197 % d ≠ 0 := by
  apply block_sound 15 308436197 2 d ?_ hl hu
  decide +kernel

theorem nondiv_146198757377 (d : Nat) (hl : 2 ≤ d) (hu : d < 524290) : 146198757377 % d ≠ 0 := by
  apply block_sound 19 146198757377 2 d ?_ hl hu
  decide +kernel

end BranchTrialCertificate
