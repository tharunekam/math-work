/-
The sponsor's physical moving-strip and prefix lemmas are private to this
module. This extension is appended after its unchanged pinned source. It
exposes a finite sufficient condition using only its public definitions.
-/
namespace Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix

open Rule30PeriodTwoMass (tr gstep GWord)

/-- Read one G test from the packed row sampled sixteen steps before the cut. -/
theorem gtest_of_strip_sample (n q w y : Nat) (hn : 3 ≤ n)
    (lo : ∀ d, d < 16 → y.testBit d = ether (cut n - 16) d)
    (hi : ∀ j, j < w → y.testBit (16 + j) = lanes q (cut n - 16) (j + 2))
    (i : Nat) (h : i < w) :
    gstep (tr (row n q)) (cut n+i) =
      (if (cut n+i)%2=1 then tr y (16+i) else tr y (14+i) || tr y (16+i)) := by
  let a := cut n - 16
  have pos : 0 < n := by omega
  have enough : 16 ≤ cut n := by unfold cut; omega
  have align : a + 16 = cut n := by dsimp [a]; omega
  have rowEq (d : Nat) (hd : d < 16+w) : read (row n q) a d = read y 0 d := by
    change read (row n q) a d = y.testBit d
    by_cases h : d < 16
    · exact (untouched n q a d pos (by omega)).trans (lo d h).symm
    · let j := d-16
      have idx : d = 16+j := by dsimp [j]; omega
      have lim : j < w := by omega
      have lane := lanes_match n q pos a (by omega) (j+2)
      rw [show cut n-a-2+(j+2)=d by omega] at lane
      exact lane.trans (by simpa only [← idx] using (hi j lim).symm)
  have obs (u : Nat) (hu : u < 16+w) : tr (row n q) (a+u) = tr y u := by
    have h := propagate _ _ a 0 (16+w) rowEq u 0 (by omega)
    simpa only [Nat.zero_add] using h
  have cur := obs (16+i) (by omega)
  have old := obs (14+i) (by omega)
  rw [show a+(16+i)=cut n+i by omega] at cur
  rw [show a+(14+i)=cut n+i-2 by omega] at old
  have nz : cut n+i ≠ 0 := by omega
  simp only [gstep, if_neg nz, cur, old]

/-- Every G test through the advertised horizon follows from the finite sample. -/
theorem gword_of_strip_sample (n q w y : Nat) (hn : 3 ≤ n)
    (lo : ∀ d, d < 16 → y.testBit d = ether (cut n-16) d)
    (hi : ∀ j, j < w → y.testBit (16+j) = lanes q (cut n-16) (j+2))
    (checks : ∀ i, i < w →
      (if (cut n+i)%2=1 then tr y (16+i) else tr y (14+i) || tr y (16+i)) = true) :
    GWord (tr (row n q)) (cut n+w) := by
  apply (word_iff_tail n q w (by omega)).2
  intro i h
  rw [gtest_of_strip_sample n q w y hn lo hi i h]
  exact checks i h

#print axioms gtest_of_strip_sample
#print axioms gword_of_strip_sample

end Ruliology.CellularAutomata.Rule30MassCounterexamples.Suffix
