import W51Rule30Line

/-! A finite physical counterexample to the same inversion using only 21 eastern bits. -/
namespace W51.RightCollarExample

open W51.Rule30Line

def seed (x : Int) : Bool :=
  decide (x ∈ ([-57,-50,-43,-36,-29,-22,-15,-8,-1,6,22] : List Int))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_before : ∀ t : Fin 63, reading seed t = decide (t.val%2=1) := by decide +kernel

/-- The first 21 right cells have just the black cell at +6. The first 64
western cells match the required ether. The center first violates alternation
at time 63 because of the second eastern black cell at position +22. -/
theorem sharp :
    (∀ j : Fin 21, seed ((j.val:Int)+1) = decide (j.val=5)) ∧
    (∀ j : Fin 64, seed (-(j.val:Int)) = decide (j.val%7=1)) ∧
    (∀ t < 63, whole seed t 0 = decide (t%2=1)) ∧ whole seed 63 0 = false := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro t ht
    exact (reading_eq seed t).symm.trans (all_before ⟨t, ht⟩)
  · rw [← reading_eq seed]
    decide +kernel

#print axioms sharp
end W51.RightCollarExample
