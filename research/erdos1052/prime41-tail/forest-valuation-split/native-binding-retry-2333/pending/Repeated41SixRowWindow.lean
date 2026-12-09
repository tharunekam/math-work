import Repeated41TailRows

/-! Independent six-row arithmetic composition, pending pinned Lean verification. -/
namespace Repeated41SixRowWindow
open Repeated41TailRows

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 35000

def rows : List (Nat × List Nat) := [
  (19, [229]),
  (43, [173]),
  (1867, [44809, 4481]),
  (1873, [44953, 19]),
  (1889, [45337, 22669, 2267]),
  (1907, [1807837, 903919, 11299])]

def classDivisors : List Nat := [5, 7, 13, 23, 31, 109, 167, 173, 1823, 1831, 1847, 1861, 1871, 1877, 1879, 1901]

private theorem rowsPass : rows.all rowB = true := by decide +kernel

private theorem classPass : classDivisors.all (fun d => decide (d%8=5 ∨ d%8=7)) = true := by
  decide +kernel

private def excluded (v : Nat) : Bool :=
  ((decide (v%2=0) || decide (v%3=0)) ||
    classDivisors.any (fun d => decide (v%d=0))) ||
    rows.any (fun row => decide (v%row.1=0))

private theorem window : (List.range 92).all (fun j => excluded (1821+j)) = true := by
  decide +kernel

/-- The six previous successor-chain rows and the all-divisor classes exclude the entire short interval. -/
theorem six_row_lower {u : Nat} (cutoff : 3642 ≤ 2*u) (odd : u%2=1)
    (no3 : ¬3 ∣ 2*u) (classes : ∀ d, d∣u → d%8=1 ∨ d%8=3)
    (supported : Nat → Prop)
    (seed : ∀ p, Admissible p → p ∣ 2^(2*u)+1 → supported p)
    (child : ∀ a b, supported a → Admissible b → b ∣ a+1 → supported b)
    (forbidden : ∀ p, p ≤ 18128 → ¬ supported p) : 3826 ≤ 2*u := by
  by_cases big : 1913 ≤ u
  · omega
  · have mem : u-1821 ∈ List.range 92 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp window (u-1821) mem
    rw [show 1821+(u-1821)=u by omega] at h
    simp only [excluded, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((ev | three) | bad) | inRows
    · omega
    · exact False.elim (no3 (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero three) 2))
    · obtain ⟨d,hd,div⟩ := List.any_eq_true.mp bad
      have cl := of_decide_eq_true (List.all_eq_true.mp classPass d hd)
      have allowed := classes d (Nat.dvd_of_mod_eq_zero (of_decide_eq_true div))
      omega
    · obtain ⟨r,hr,div⟩ := List.any_eq_true.mp inRows
      exact False.elim ((row_excludes odd seed child forbidden r (List.all_eq_true.mp rowsPass r hr))
        (Nat.dvd_of_mod_eq_zero (of_decide_eq_true div)))

end Repeated41SixRowWindow
#print axioms Repeated41SixRowWindow.six_row_lower
