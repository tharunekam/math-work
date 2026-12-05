import W96TripleFingerprint
import Mathlib.Algebra.CharP.Defs

/-! Balanced-triple fingerprints recover a divisibility constraint on the
characteristic of an arbitrary field from affine exponential equations. -/

namespace W96TripleFingerprint

/-- Multiplying three affine exponential equations recovers their exponent sum. -/
theorem Triple.affine_product {K : Type*} [Field K] (r : Triple) (G A t : K)
    (h : r.All (fun x => G^x = A*((x : K)+t))) :
    r.shifted t * A^3 = G^r.total := by
  calc
    r.shifted t * A^3 =
        (A*((r.a : K)+t)) * (A*((r.b : K)+t)) * (A*((r.c : K)+t)) := by
      unfold Triple.shifted
      ring
    _ = G^r.a * G^r.b * G^r.c := by rw [← h.1, ← h.2.1, ← h.2.2]
    _ = G^r.total := by simp only [Triple.total, pow_add]

/-- Every balanced collision of actual graph marks gives the same linear root. -/
theorem Collision.linear_of_affine {K : Type*} [Field K] (r : Collision) (G A t : K)
    (hA : A ≠ 0) (h : r.All (fun x => G^x = A*((x : K)+t))) :
    (r.slope : K)*t + (r.intercept : K) = 0 := by
  apply r.linear_of_shifted
  apply mul_right_cancel₀ (pow_ne_zero 3 hA)
  rw [r.left.affine_product G A t h.1, r.right.affine_product G A t h.2, r.balanced]

/-- The field characteristic divides the determinant of any two balanced
collisions on the same graph, with no finiteness or order assumption on G.
For characteristic zero this says that the integer determinant vanishes. -/
theorem Collision.characteristic_dvd_det {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (r s : Collision) (G A B : K) (hA : A ≠ 0)
    (hr : r.All (fun x => G^x = A*(x : K)+B))
    (hs : s.All (fun x => G^x = A*(x : K)+B)) : (p : ℤ) ∣ r.det s := by
  have normalize (x : ℕ) (h : G^x = A*(x : K)+B) : G^x = A*((x : K)+B/A) := by
    calc
      G^x = A*(x : K)+B := h
      _ = A*(x : K)+(B/A)*A := by rw [div_mul_cancel₀ B hA]
      _ = A*((x : K)+B/A) := by ring
  have linear (z : Collision) (h : z.All (fun x => G^x = A*(x : K)+B)) :
      (z.slope : K)*(B/A) + (z.intercept : K) = 0 :=
    z.linear_of_affine G A (B/A) hA
      ⟨⟨normalize _ h.1.1, normalize _ h.1.2.1, normalize _ h.1.2.2⟩,
        ⟨normalize _ h.2.1, normalize _ h.2.2.1, normalize _ h.2.2.2⟩⟩
  apply (CharP.intCast_eq_zero_iff K p _).mp
  unfold Collision.det
  push_cast
  linear_combination (r.slope : K) * linear s hs - (s.slope : K) * linear r hr

end W96TripleFingerprint
