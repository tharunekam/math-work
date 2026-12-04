module

public import W21Rule30.SponsorAllLateBands

/-! Same-site Hamming separation at the later front of every sufficiently late
singleton row from *every* earlier row. Uses the sponsor's exact dynamics.
The existential widths and ages below do not bound a center discrepancy. -/

@[expose] public section

namespace MathFleetW21Rule30.SponsorBands

open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals Rule30LeftUnbounded

/-- Compare at the *same physical site* measured from the later left edge. -/
def pastDiff (u t k : Nat) : Prop :=
  cell t ((k : Int) - u) ≠ cell u ((k : Int) - u)

private theorem bounded_lags (K b : Nat) :
    ∃ E A : Nat, ∀ p : Nat, 0 < p → p ≤ K → ∀ t : Nat, A ≤ t →
      ∃ j : Nat, b ≤ j ∧ j ≤ E ∧
        cell t ((j : Int) - t) ≠ cell (t+p) ((j : Int) - t) := by
  induction K with
  | zero =>
    refine ⟨b, 0, ?_⟩
    intro p hp hK
    omega
  | succ K ih =>
    obtain ⟨E, A, allSmall⟩ := ih
    obtain ⟨F, B, last⟩ := fixed_lag_band (K+1) b (by omega)
    refine ⟨max E F, max A B, ?_⟩
    intro p hp hK t ht
    by_cases small : p ≤ K
    · obtain ⟨j, lo, hi, d⟩ := allSmall p hp small t (by omega)
      exact ⟨j, lo, by omega, d⟩
    · have eq : p = K+1 := by omega
      subst p
      obtain ⟨j, lo, hi, d⟩ := last t (by omega)
      exact ⟨j, lo, by omega, d⟩

/-- At each sufficiently late age, every distinct earlier row differs somewhere
in the very same bounded interval of depths from the later left edge. -/
theorem all_late_past_hit (b : Nat) :
    ∃ R : Nat, b ≤ R ∧ ∃ T : Nat, R < T ∧ ∀ u : Nat, T ≤ u →
      ∀ t : Nat, t < u → ∃ k : Nat, b ≤ k ∧ k ≤ R ∧ pastDiff u t k := by
  obtain ⟨K, bk, U, black⟩ := D_infinitely_many_black b
  obtain ⟨E, A, small⟩ := bounded_lags K b
  refine ⟨E+K, by omega, max (E+K+1) (max U (A+K)), by omega, ?_⟩
  intro u hu t ht
  by_cases hp : u-t ≤ K
  · obtain ⟨j, bj, je, diff⟩ := small (u-t) (by omega) hp t (by omega)
    refine ⟨j+(u-t), by omega, by omega, ?_⟩
    unfold pastDiff
    have site : ((j+(u-t) : Nat) : Int) - (u : Int) = (j : Int) - t := by omega
    rw [site]
    simpa only [show t+(u-t)=u by omega] using diff
  · refine ⟨K, by omega, by omega, ?_⟩
    have earlier := cell_eq_false_of_lt t ((K : Int) - u) (by omega)
    have later : cell u ((K : Int) - u) = true := black u (by omega)
    unfold pastDiff
    rw [earlier, later]
    decide

/-- Uniform, all-past separation. A single interval [b,R] and threshold T work
for all later ages u≥T and all earlier ages t<u. All chosen sites k-u are
strictly western (k≤R<T≤u); their physical positions are pairwise distinct. -/
theorem all_late_past_hamming (M b : Nat) :
    ∃ R : Nat, b ≤ R ∧ ∃ T : Nat, R < T ∧ ∀ u : Nat, T ≤ u →
      ∀ t : Nat, t < u → ∃ js : List Nat, js.length = M ∧ js.Nodup ∧
        ∀ j ∈ js, b ≤ j ∧ j ≤ R ∧ pastDiff u t j := by
  induction M with
  | zero =>
    exact ⟨b, by omega, b+1, by omega, fun _ _ _ _ =>
      ⟨[], rfl, by simp, by simp⟩⟩
  | succ M ih =>
    obtain ⟨E, be, A, ea, hits⟩ := ih
    obtain ⟨F, ef, B, fb, later⟩ := all_late_past_hit (E+1)
    refine ⟨F, by omega, max A B, by omega, ?_⟩
    intro u hu t ht
    obtain ⟨js, len, nd, valid⟩ := hits u (by omega) t ht
    obtain ⟨k, ek, kf, dk⟩ := later u (by omega) t ht
    have fresh : k ∉ js := by
      intro hk
      have le := (valid k hk).2.1
      omega
    refine ⟨k::js, by simp [len], List.nodup_cons.mpr ⟨fresh,nd⟩, ?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with eq | old
    · subst j
      exact ⟨by omega, kf, dk⟩
    · obtain ⟨bj, je, d⟩ := valid j old
      exact ⟨bj, by omega, d⟩

end MathFleetW21Rule30.SponsorBands
