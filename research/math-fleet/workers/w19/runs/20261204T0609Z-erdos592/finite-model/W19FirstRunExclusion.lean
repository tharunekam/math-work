import W19FirstRunCheck
namespace W19FirstRunExclusion
open W19FirstRunInvariant W19FirstRunCheck

theorem initial : Good (0,0,0) := by decide
theorem excludes : ¬Good (52,52,52) := by decide
/-- No finite common physical leaf word passes all three pair checks
for the four-level 23432/1111 first/noninitial-run pattern. -/
theorem no_triangle_word (w : List Nat) (h : ∀ a ∈ w, a<12) :
    run (0,0,0) w ≠ some (52,52,52) := fun hit =>
  excludes (run_good icheck_ok rcheck_ok initial h hit)
end W19FirstRunExclusion
