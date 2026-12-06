import W51ForcedEight0
import W51ForcedEight1
import W51ForcedEight2
import W51ForcedEight3
import W51ForcedEight4
import W51ForcedEight5
import W51ForcedEight6
import W51ForcedEight7

/-! The finite western subcase of Hee-San's R2.H1 with one white phase
in an eight-tick period. The 80-tick uniform bound is attained. -/
namespace W51.ForcedEight
open W51.ForcedHalf W51.ForcedPacked

private theorem catalogue (phase : Fin 8) (c : Fin 256) :
    ∃ x, x<2^64 ∧ Accepts phase.val c.val x := by
  have small := phase.isLt
  rcases (show phase.val=0 ∨ phase.val=1 ∨ phase.val=2 ∨ phase.val=3 ∨ phase.val=4 ∨ phase.val=5 ∨ phase.val=6 ∨ phase.val=7 by omega) with
    h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · rw [h0]; exact W51.ForcedEight0.table c
  · rw [h1]; exact W51.ForcedEight1.table c
  · rw [h2]; exact W51.ForcedEight2.table c
  · rw [h3]; exact W51.ForcedEight3.table c
  · rw [h4]; exact W51.ForcedEight4.table c
  · rw [h5]; exact W51.ForcedEight5.table c
  · rw [h6]; exact W51.ForcedEight6.table c
  · rw [h7]; exact W51.ForcedEight7.table c

theorem breaks_by_eighty (phase : Fin 8) (X : Nat → Nat → Bool)
    (ex : Evolves (driver phase.val) X) (finite : ∀ j, 64≤j → X 0 j=false) :
    ∃ t, t≤80 ∧ driver phase.val t=true ∧ X t 0=driver phase.val (t+1) :=
  of_table phase.val (catalogue phase) X ex finite

private def maximizer : Nat := 13338709435641952199
private def observations := scan (driver 1) 81 0 maximizer

set_option maxRecDepth 30000 in
private theorem sharp_replay :
    (∀ t : Fin 80, driver 1 t.val=true → observations.testBit t.val≠driver 1 (t.val+1)) ∧
    driver 1 80=true ∧ observations.testBit 80=driver 1 81 := by decide +kernel

theorem last_tick_attained :
    ∃ X, Evolves (driver 1) X ∧ (∀ j, 64≤j → X 0 j=false) ∧
      (∀ t, t<80 → driver 1 t=true → X t 0≠driver 1 (t+1)) ∧
      driver 1 80=true ∧ X 80 0=driver 1 81 := by
  let X := cells (driver 1) maximizer
  refine ⟨X,physical _ _,?_,?_,sharp_replay.2.1,?_⟩
  · intro j large
    have h : maximizer<2^64 := by decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_of_le (by decide) large))
  · intro t early on
    have bit := sharp_replay.1 ⟨t,early⟩ on
    change (scan (driver 1) 81 0 maximizer).testBit t≠_ at bit
    rwa [scan_value _ _ _ _ (by omega)] at bit
  · exact (scan_value (driver 1) maximizer 81 80 (by decide)).symm.trans sharp_replay.2.2

#print axioms breaks_by_eighty
#print axioms last_tick_attained
end W51.ForcedEight
