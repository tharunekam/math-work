module
prelude
public import NearTripleDeformation

@[expose] public section
namespace Erdos41.NearTripleDeformation

def shift (f u v : Nat → Int) (step : Int) (i : Nat) : Int :=
  f i + step * (u i - v i)

/-- The measured discrepancy of a changed triple is its old discrepancy
plus the chosen lattice step times the signed difference of trial readings. -/
theorem shift_difference (f u v : Nat → Int) (step : Int) (s t : Sites) :
    difference (shift f u v step) s t =
      difference f s t + step * (difference u s t - difference v s t) := by
  unfold difference Sites.value shift
  simp only [Int.mul_sub, Int.mul_add]
  omega

/-- If neither orientation can be certified simultaneously, one actual pair
of old triples has a nonzero discrepancy in the prescribed short progression. -/
theorem step_distinguishes {f u v : Nat → Int} {H step : Int} (old : B3 f)
    (hu : bounded u H) (hv : bounded v H)
    (rigid : ¬(B3 (shift f u v step) ∧ B3 (shift f v u step))) :
    ∃ s t : Sites, ∃ k : Int, k ≠ 0 ∧ -(6*H) ≤ k ∧ k ≤ 6*H ∧
      difference f s t = step*k ∧ difference f s t ≠ 0 ∧
      difference u s t ≠ difference v s t := by
  apply Classical.byContradiction
  intro none
  have direction (a b : Nat → Int) (ha : bounded a H) (hb : bounded b H)
      (unequal : ∀ s t, difference a s t ≠ difference b s t →
                         difference u s t ≠ difference v s t) :
      B3 (shift f a b step) := by
    intro s t collision
    have changed : difference (shift f a b step) s t = 0 := by
      unfold difference
      omega
    rw [shift_difference] at changed
    by_cases zero : difference f s t = 0
    · apply old s t
      unfold difference at zero
      omega
    · let k := difference b s t - difference a s t
      have neg : difference a s t - difference b s t = -k := by
        dsimp [k]
        omega
      rw [neg, Int.mul_neg] at changed
      have eq : difference f s t = step*k := by omega
      have nz : k ≠ 0 := by
        intro h
        rw [h, Int.mul_zero] at eq
        exact zero eq
      have ah := form_bounds ha s t
      have bh := form_bounds hb s t
      have lo : -(6*H) ≤ k := by dsimp [k]; omega
      have hi : k ≤ 6*H := by dsimp [k]; omega
      have ab : difference a s t ≠ difference b s t := by
        intro same
        apply nz
        dsimp [k]
        omega
      exact False.elim (none ⟨s,t,k,nz,lo,hi,eq,zero,unequal s t ab⟩)
  exact rigid ⟨direction u v hu hv (fun _ _ bad => bad),
    direction v u hv hu (fun _ _ bad eq => bad eq.symm)⟩

end Erdos41.NearTripleDeformation
#print axioms Erdos41.NearTripleDeformation.shift_difference
#print axioms Erdos41.NearTripleDeformation.step_distinguishes
