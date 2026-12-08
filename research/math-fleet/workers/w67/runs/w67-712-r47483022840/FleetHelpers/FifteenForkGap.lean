prelude
import Init.Core
import Init.Data.List.Basic
import Init.Data.Nat.Lemmas
import Init.Omega

namespace FleetHelpers.FifteenForkGap

def forks (d : Nat) : Nat := d * (d - 1) / 2

def smallerForks : List Nat → Nat
  | [] => 0
  | d :: ds => forks d + smallerForks ds

def losses : List Nat → Nat
  | [] => 0
  | d :: ds => (10 - forks d) + losses ds

theorem small_row (d : Nat) (h : d ≤ 5) :
    forks d ≤ 10 ∧ (10 - forks d = 0 ∨ 10 - forks d = 4 ∨ 7 ≤ 10 - forks d) := by
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem total_and_loss (ds : List Nat) (h : ∀ d, d ∈ ds → d ≤ 5) :
    smallerForks ds + losses ds = 10 * ds.length ∧
      (losses ds = 0 ∨ losses ds = 4 ∨ 7 ≤ losses ds) := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd : d ≤ 5 := h d (List.Mem.head ds)
    have hds : ∀ e, e ∈ ds → e ≤ 5 := fun e he => h e (List.Mem.tail d he)
    obtain ⟨sum, tail⟩ := ih hds
    obtain ⟨cap, row⟩ := small_row d hd
    simp only [smallerForks, losses, List.length_cons]
    constructor
    · omega
    · rcases row with hr | hr | hr <;> rcases tail with ht | ht | ht <;> omega

theorem no_154 (six : Nat) (ds : List Nat) (hc : six ≤ 2)
    (hlen : ds.length + six = 15) (hd : ∀ d, d ∈ ds → d ≤ 5) :
    15 * six + smallerForks ds ≠ 154 := by
  obtain ⟨hs, hcases⟩ := total_and_loss ds hd
  rcases hcases with h | h | h <;> omega

theorem no_28_holes (six : Nat) (ds : List Nat) (hc : six ≤ 2)
    (hlen : ds.length + six = 15) (hd : ∀ d, d ∈ ds → d ≤ 5) :
    455 - 273 - (15 * six + smallerForks ds) ≠ 28 := by
  have h := no_154 six ds hc hlen hd
  omega

end FleetHelpers.FifteenForkGap
