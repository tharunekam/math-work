import W51ForcedWhiteResetTemplate
import W51ForcedRunInverse

/-! The low bits of the unconstrained part of the original western
seed select the white duration following a black run of at least nine
ticks. Every desired duration selects exactly one residue. -/
namespace W51.ConsecutiveRunResidue

open W51.WhiteResetTemplate W51.ForcedRunJump W51.ForcedRunInverse W51.PhysicalBlackRun W51.PhysicalRunPair W51.ForcedRunClock

def word (k : Nat) :=
  W51.SevenHistory.pack (fun j => if j<k then pattern j else !(pattern j)) (k+1) 0

private theorem word_at (k j : Nat) (inside : j<k+1) :
    (word k).testBit j=if j<k then pattern j else !(pattern j) := by
  have eq := W51.SevenHistory.packed_value (fun i => if i<k then pattern i else !(pattern i)) (k+1) 0 j inside
  simpa only [word,Nat.zero_add] using eq

theorem first_iff_word (n k : Nat) :
    W51.ForcedHalf.First (fun j => n.testBit j) pattern k ↔ n%2^(k+1)=word k%2^(k+1) := by
  rw [same_mod]
  constructor
  · intro first j inside
    rw [word_at k j inside]
    by_cases early : j<k
    · rw [if_pos early]
      exact first.1 j early
    · rw [if_neg early,show j=k by omega]
      have ne := first.2
      cases a : n.testBit k <;> cases b : pattern k <;> simp_all
  · intro bits
    constructor
    · intro j early
      have eq := bits j (by omega)
      rwa [word_at k j (by omega),if_pos early] at eq
    · have eq := bits k (by omega)
      rw [word_at k k (by omega),if_neg (Nat.lt_irrefl _)] at eq
      cases a : n.testBit k <;> cases b : pattern k <;> simp_all

/-- For each pair of lengths d+1 and k+1, this constructs the unique
low-(k+1)-bit residue of the high input that yields the white length.
The two-adic input condition is independent of every eastern cell. -/
theorem class_for_pair (d k : Nat) : ∃ a, a<2^(k+1) ∧ ∀ q,
    W51.ForcedHalf.First (fun j => (burst d q).testBit j) pattern k ↔ q%2^(k+1)=a := by
  obtain ⟨a,⟨small,eq⟩,_⟩ := unique_input d (word k) (k+1)
  rw [run_state] at eq
  refine ⟨a,small,?_⟩
  intro q
  rw [first_iff_word,←eq,residue_iff,Nat.mod_eq_of_lt small]

/-- At any observation site of any full trajectory, these two
consecutive run lengths occur exactly on one residue of q. -/
theorem physical (d k : Nat) (long : 9≤d+1) : ∃ a, a<2^(k+1) ∧
    ∀ (s : Nat → Int → Bool), W51.SevenHistory.Evolves s → ∀ T c K q,
      (∀ j, K≤j → west s T c 0 j=false) → s T c=true → packed s T c K=lift d q →
      (WhiteRun s (T+(d+1)) c k ↔ q%2^(k+1)=a) := by
  obtain ⟨a,small,classes⟩ := class_for_pair d k
  refine ⟨a,small,?_⟩
  intro s ev T c K q finite active row
  obtain ⟨run,westEnd⟩ := next_white_row s ev T c K d q finite active row
  have ended : W51.BlackWave.EndRun s T (d+1) c := by
    constructor
    · intro t lower upper
      have atTime := run.1 (t-T) (by omega)
      change s (T+(0+(t-T))) c=true at atTime
      rwa [show T+(0+(t-T))=t by omega] at atTime
    · simpa only [drive,Nat.zero_add,Nat.add_assoc] using run.2
  obtain ⟨right,two,_,_,_⟩ := W51.BlackWave.release s ev T (d+1) c ended long
  exact (white_iff_first s ev _ c (burst d q) k westEnd ended.2 right two).trans (classes q)

#print axioms first_iff_word
#print axioms class_for_pair
#print axioms physical
end W51.ConsecutiveRunResidue
