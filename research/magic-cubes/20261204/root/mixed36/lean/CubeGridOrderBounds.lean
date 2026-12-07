import Std

/-! Conditional consequences of excluding a bounded two-column strip. The bound on
the actual strips is external finite computation. The declarations below prove
the order and cube-spacing implications of such a bound for every height. -/

namespace CubeGridResearch.OrderBounds

private def downward (a b c d e f g h i : Bool) : Bool :=
  (!b || a) && (!c || b) && (!e || d) && (!f || e) &&
  (!h || g) && (!i || h) && (!d || a) && (!g || d) &&
  (!e || b) && (!h || e) && (!f || c) && (!i || f)

private def cardinality (a b c d e f g h i : Bool) : Nat :=
  ([a,b,c,d,e,f,g,h,i].filter id).length

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem sorted_shapes : ∀ a b c d e f g h i : Bool,
    downward a b c d e f g h i = true →
    (7 ≤ cardinality a b c d e f g h i → (f || h) = true) ∧
    (5 ≤ cardinality a b c d e f g h i → ((c && d) || (g && b)) = true) ∧
    (4 ≤ cardinality a b c d e f g h i →
      ((c && d) || (g && b)) = false → (a && b && d && e) = true) := by
  decide

/-- If the largest cube in each of the two lower strips exceeds H, neither
hook can be contained in cube values at most T when 2T−1≤H. -/
theorem no_small_hooks {a b c d f g h H T : Nat}
    (apos : 0 < a) (fa : f+a=c+d) (ha : h+a=g+b)
    (hf : H < f) (hh : H < h) (hT : T+T ≤ H+1) :
    ¬(c ≤ T ∧ d ≤ T) ∧ ¬(g ≤ T ∧ b ≤ T) := by omega

private theorem cube_succ (x : Nat) :
    (x+1)^3 = x^3 + x*x + x*x + x*x + x + x + x + 1 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.add_mul]
  omega

/-- At least one member of a pair above height H forces this positive
difference of cubes to span at least the consecutive-cube gap at H. -/
theorem gap_from_upper {u v H : Nat} (hu : u < v) (hv : H < v) :
    (H+1)^3-H^3 ≤ v^3-u^3 := by
  let k := v-1
  have he : k+1=v := by dsimp [k]; omega
  have hH : H ≤ k := by dsimp [k]; omega
  have hU : u ≤ k := by dsimp [k]; omega
  have hs := Nat.mul_le_mul hH hH
  have hc : u^3 ≤ k^3 := by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hU hU) hU
  rw [← he, cube_succ H, cube_succ k]
  omega

#print axioms sorted_shapes
#print axioms no_small_hooks
#print axioms gap_from_upper

end CubeGridResearch.OrderBounds
