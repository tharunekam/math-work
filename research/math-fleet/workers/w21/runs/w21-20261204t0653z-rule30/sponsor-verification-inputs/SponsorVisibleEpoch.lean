module

public import Ruliology.CellularAutomata.Rule30HorizontalVocabulary

/-!
# Distinct initial windows of eastern observations beside a periodic center

The sponsor kit's `fresh_initial_segment` distinguishes the western snapshots.
Its masked version of Jen's `determine` reconstructs those snapshots from the
center and the eastern neighbor restricted to white-center times. Starts are
aligned to the proposed center period. No factor-complexity API is needed.
-/

@[expose] public section

namespace MathFleetW21Rule30.SponsorBands

open Ruliology.CellularAutomata
open Rule30Jen Rule30MaskedJen Rule30HorizontalDiversity Rule30HorizontalVocabulary

/-- If the singleton center repeats from `N` with positive period `p`, every
two of the first `n+K+1` aligned `n`-epoch windows eventually differ on an
eastern observation made at a white-center phase. -/
theorem visible_epoch_windows_distinct (p N : Nat) (hp : 0 < p)
    (period : ∀ t : Nat, N ≤ t → cell (t+p) 0 = cell t 0) (K : Nat) :
    ∃ n0 : Nat, ∀ n : Nat, n0 ≤ n → ∀ i j : Nat, i < j → j ≤ n+K →
      ∃ s : Nat, s < p*n ∧ cell (N+p*i+s) 0 = false ∧
        cell (N+p*i+s) 1 ≠ cell (N+p*j+s) 1 := by
  have aligned (r s : Nat) : cell (N+p*r+s) 0 = cell (N+s) 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have time : N+p*(r+1)+s = (N+p*r+s)+p := by
        rw [Nat.mul_succ]
        omega
      rw [time]
      exact (period (N+p*r+s) (by omega)).trans ih
  obtain ⟨W, fresh⟩ := fresh_initial_segment (N+p*K)
  refine ⟨W, ?_⟩
  intro n hn i j hij hj
  have scaled : n ≤ p*n := by
    calc
      n = 1*n := (Nat.one_mul n).symm
      _ ≤ p*n := Nat.mul_le_mul_right n hp
  have jBound : N+p*j ≤ p*n+(N+p*K) := by
    have h := Nat.mul_le_mul_left p hj
    rw [Nat.mul_add] at h
    omega
  have first : N+p*i < N+p*j :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hp) N
  have different := fresh (p*n) (Nat.le_trans hn scaled) (N+p*j) jBound (N+p*i) first
  apply Classical.byContradiction
  intro absent
  apply different
  have both (s : Nat) : cell (N+p*i+s) 0 = cell (N+p*j+s) 0 :=
    (aligned i s).trans (aligned j s).symm
  have mask (s : Nat) (hs : s < p*n) :
      orCol 0 (N+p*i+s) = orCol 0 (N+p*j+s) := by
    change (cell (N+p*i+s) 0 || cell (N+p*i+s) 1) =
      (cell (N+p*j+s) 0 || cell (N+p*j+s) 1)
    rw [← both s]
    cases h : cell (N+p*i+s) 0 with
    | false =>
      exact Classical.byContradiction fun bad => absent ⟨s, hs, h, bad⟩
    | true => rfl
  have bit (k : Nat) (hk : k < p*n+1) :
      cell (N+p*i) (-(k : Int)) = cell (N+p*j) (-(k : Int)) := by
    have recovered := (determine (t₁ := N+p*i) (t₂ := N+p*j) (i := 0) (p*n)
      (fun s _ => both s) mask k 0 (by omega)).1
    simpa only [Nat.add_zero, Int.zero_sub] using recovered
  simpa [row, List.map_inj_left] using bit

end MathFleetW21Rule30.SponsorBands
