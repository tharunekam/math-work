import W21Rule30.PrefixExtensionClassification

/-!
# Iterated even-step prefix extensions

This connects powers of the bounded-width prefix map with genuine iterates of
the white-boundary finite-left evolution. It supplies a uniform bridge for
testing longer prefix mechanisms; it does not prove that all finite seeds
eventually violate a periodic boundary constraint.
-/

namespace MathFleetW21Rule30.BoundaryResearch

def prefixIter : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => prefixMap (prefixIter n x)

def returnIter : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => returnStep (returnIter n x)

theorem prefixMap_shift_right_all (k x : ℕ) :
    prefixMap (x >>> k) = prefixMap x >>> k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        prefixMap (x >>> (k + 1)) = prefixMap ((x >>> k) >>> 1) := by
          rw [shift_right_add]
        _ = prefixMap (x >>> k) >>> 1 := prefixMap_shift_right (x >>> k)
        _ = (prefixMap x >>> k) >>> 1 := congrArg (fun y : ℕ => y >>> 1) ih
        _ = prefixMap x >>> (k + 1) := shift_right_add _ _ _

theorem prefixIter_eq_returnIter_shift (n x : ℕ) :
    prefixIter n x = returnIter n x >>> (2 * n) := by
  induction n with
  | zero => simp [prefixIter, returnIter]
  | succ n ih =>
      calc
        prefixIter (n + 1) x = prefixMap (prefixIter n x) := rfl
        _ = prefixMap (returnIter n x >>> (2 * n)) := congrArg prefixMap ih
        _ = prefixMap (returnIter n x) >>> (2 * n) :=
          prefixMap_shift_right_all _ _
        _ = (returnStep (returnIter n x) >>> 2) >>> (2 * n) :=
          congrArg (fun y : ℕ => y >>> (2 * n)) (prefixMap_eq _)
        _ = returnIter (n + 1) x >>> (2 * (n + 1)) := by
          rw [shift_right_add]
          change returnStep (returnIter n x) >>> (2 + 2 * n) =
            returnStep (returnIter n x) >>> (2 * (n + 1))
          congr 1
          omega

theorem prefixIter_fixed_iff (n x : ℕ) :
    prefixIter n x = x ↔ returnIter n x >>> (2 * n) = x := by
  rw [prefixIter_eq_returnIter_shift]

end MathFleetW21Rule30.BoundaryResearch
