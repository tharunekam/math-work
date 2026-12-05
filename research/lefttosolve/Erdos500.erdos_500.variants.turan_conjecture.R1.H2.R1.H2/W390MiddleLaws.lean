import W390BoundaryProfiles
import W390BoundaryLayers

/-! The quartet constraints on the six five-bit light-pair rows. -/
namespace W390WeightedBoundary

open W390AnchoredWitness

abbrev PairCompatible (a b : Fin 1024) (s : Fin 32) :=
  AllowedCount (bit s.val 0 + bit s.val 1 + bit a.val 0 + bit b.val 0) ∧
  AllowedCount (bit s.val 0 + bit s.val 2 + bit a.val 1 + bit b.val 1) ∧
  AllowedCount (bit s.val 0 + bit s.val 3 + bit a.val 2 + bit b.val 2) ∧
  AllowedCount (bit s.val 0 + bit s.val 4 + bit a.val 3 + bit b.val 3) ∧
  AllowedCount (bit s.val 1 + bit s.val 2 + bit a.val 4 + bit b.val 4) ∧
  AllowedCount (bit s.val 1 + bit s.val 3 + bit a.val 5 + bit b.val 5) ∧
  AllowedCount (bit s.val 1 + bit s.val 4 + bit a.val 6 + bit b.val 6) ∧
  AllowedCount (bit s.val 2 + bit s.val 3 + bit a.val 7 + bit b.val 7) ∧
  AllowedCount (bit s.val 2 + bit s.val 4 + bit a.val 8 + bit b.val 8) ∧
  AllowedCount (bit s.val 3 + bit s.val 4 + bit a.val 9 + bit b.val 9)

theorem clean_pair (e : Signal) (law : W390LinkVC.CleanLaw e) (p : Fin 6) :
    PairCompatible (rowMask e (lightPair p).1) (rowMask e (lightPair p).2) (middleMask e p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [middle_bit e p (0 : Fin 5), middle_bit e p (1 : Fin 5), row_bit e (lightPair p).1 (0 : Fin 10), row_bit e (lightPair p).2 (0 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 4 5
  · rw [middle_bit e p (0 : Fin 5), middle_bit e p (2 : Fin 5), row_bit e (lightPair p).1 (1 : Fin 10), row_bit e (lightPair p).2 (1 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 4 6
  · rw [middle_bit e p (0 : Fin 5), middle_bit e p (3 : Fin 5), row_bit e (lightPair p).1 (2 : Fin 10), row_bit e (lightPair p).2 (2 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 4 7
  · rw [middle_bit e p (0 : Fin 5), middle_bit e p (4 : Fin 5), row_bit e (lightPair p).1 (3 : Fin 10), row_bit e (lightPair p).2 (3 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 4 8
  · rw [middle_bit e p (1 : Fin 5), middle_bit e p (2 : Fin 5), row_bit e (lightPair p).1 (4 : Fin 10), row_bit e (lightPair p).2 (4 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 5 6
  · rw [middle_bit e p (1 : Fin 5), middle_bit e p (3 : Fin 5), row_bit e (lightPair p).1 (5 : Fin 10), row_bit e (lightPair p).2 (5 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 5 7
  · rw [middle_bit e p (1 : Fin 5), middle_bit e p (4 : Fin 5), row_bit e (lightPair p).1 (6 : Fin 10), row_bit e (lightPair p).2 (6 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 5 8
  · rw [middle_bit e p (2 : Fin 5), middle_bit e p (3 : Fin 5), row_bit e (lightPair p).1 (7 : Fin 10), row_bit e (lightPair p).2 (7 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 6 7
  · rw [middle_bit e p (2 : Fin 5), middle_bit e p (4 : Fin 5), row_bit e (lightPair p).1 (8 : Fin 10), row_bit e (lightPair p).2 (8 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 6 8
  · rw [middle_bit e p (3 : Fin 5), middle_bit e p (4 : Fin 5), row_bit e (lightPair p).1 (9 : Fin 10), row_bit e (lightPair p).2 (9 : Fin 10)]
    exact law (light (lightPair p).1) (light (lightPair p).2) 7 8

abbrev InnerLegal (s0 s1 s2 s3 s4 s5 : Fin 32) (v0 v1 v2 v3 : Fin 2) :=
  AllowedCount ((v0 : ℕ) + bit s0.val 0 + bit s1.val 0 + bit s3.val 0) ∧
  AllowedCount ((v0 : ℕ) + bit s0.val 1 + bit s1.val 1 + bit s3.val 1) ∧
  AllowedCount ((v0 : ℕ) + bit s0.val 2 + bit s1.val 2 + bit s3.val 2) ∧
  AllowedCount ((v0 : ℕ) + bit s0.val 3 + bit s1.val 3 + bit s3.val 3) ∧
  AllowedCount ((v0 : ℕ) + bit s0.val 4 + bit s1.val 4 + bit s3.val 4) ∧
  AllowedCount ((v1 : ℕ) + bit s0.val 0 + bit s2.val 0 + bit s4.val 0) ∧
  AllowedCount ((v1 : ℕ) + bit s0.val 1 + bit s2.val 1 + bit s4.val 1) ∧
  AllowedCount ((v1 : ℕ) + bit s0.val 2 + bit s2.val 2 + bit s4.val 2) ∧
  AllowedCount ((v1 : ℕ) + bit s0.val 3 + bit s2.val 3 + bit s4.val 3) ∧
  AllowedCount ((v1 : ℕ) + bit s0.val 4 + bit s2.val 4 + bit s4.val 4) ∧
  AllowedCount ((v2 : ℕ) + bit s1.val 0 + bit s2.val 0 + bit s5.val 0) ∧
  AllowedCount ((v2 : ℕ) + bit s1.val 1 + bit s2.val 1 + bit s5.val 1) ∧
  AllowedCount ((v2 : ℕ) + bit s1.val 2 + bit s2.val 2 + bit s5.val 2) ∧
  AllowedCount ((v2 : ℕ) + bit s1.val 3 + bit s2.val 3 + bit s5.val 3) ∧
  AllowedCount ((v2 : ℕ) + bit s1.val 4 + bit s2.val 4 + bit s5.val 4) ∧
  AllowedCount ((v3 : ℕ) + bit s3.val 0 + bit s4.val 0 + bit s5.val 0) ∧
  AllowedCount ((v3 : ℕ) + bit s3.val 1 + bit s4.val 1 + bit s5.val 1) ∧
  AllowedCount ((v3 : ℕ) + bit s3.val 2 + bit s4.val 2 + bit s5.val 2) ∧
  AllowedCount ((v3 : ℕ) + bit s3.val 3 + bit s4.val 3 + bit s5.val 3) ∧
  AllowedCount ((v3 : ℕ) + bit s3.val 4 + bit s4.val 4 + bit s5.val 4) ∧
  AllowedCount ((v0 : ℕ) + v1 + v2 + v3)

theorem clean_inner (e : Signal) (law : W390LinkVC.CleanLaw e) :
    InnerLegal (middleMask e 0) (middleMask e 1) (middleMask e 2) (middleMask e 3) (middleMask e 4) (middleMask e 5)
      (e 0 1 2) (e 0 1 3) (e 0 2 3) (e 1 2 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [middle_bit e 0 (0 : Fin 5), middle_bit e 1 (0 : Fin 5), middle_bit e 3 (0 : Fin 5)]
    exact law 0 1 2 4
  · rw [middle_bit e 0 (1 : Fin 5), middle_bit e 1 (1 : Fin 5), middle_bit e 3 (1 : Fin 5)]
    exact law 0 1 2 5
  · rw [middle_bit e 0 (2 : Fin 5), middle_bit e 1 (2 : Fin 5), middle_bit e 3 (2 : Fin 5)]
    exact law 0 1 2 6
  · rw [middle_bit e 0 (3 : Fin 5), middle_bit e 1 (3 : Fin 5), middle_bit e 3 (3 : Fin 5)]
    exact law 0 1 2 7
  · rw [middle_bit e 0 (4 : Fin 5), middle_bit e 1 (4 : Fin 5), middle_bit e 3 (4 : Fin 5)]
    exact law 0 1 2 8
  · rw [middle_bit e 0 (0 : Fin 5), middle_bit e 2 (0 : Fin 5), middle_bit e 4 (0 : Fin 5)]
    exact law 0 1 3 4
  · rw [middle_bit e 0 (1 : Fin 5), middle_bit e 2 (1 : Fin 5), middle_bit e 4 (1 : Fin 5)]
    exact law 0 1 3 5
  · rw [middle_bit e 0 (2 : Fin 5), middle_bit e 2 (2 : Fin 5), middle_bit e 4 (2 : Fin 5)]
    exact law 0 1 3 6
  · rw [middle_bit e 0 (3 : Fin 5), middle_bit e 2 (3 : Fin 5), middle_bit e 4 (3 : Fin 5)]
    exact law 0 1 3 7
  · rw [middle_bit e 0 (4 : Fin 5), middle_bit e 2 (4 : Fin 5), middle_bit e 4 (4 : Fin 5)]
    exact law 0 1 3 8
  · rw [middle_bit e 1 (0 : Fin 5), middle_bit e 2 (0 : Fin 5), middle_bit e 5 (0 : Fin 5)]
    exact law 0 2 3 4
  · rw [middle_bit e 1 (1 : Fin 5), middle_bit e 2 (1 : Fin 5), middle_bit e 5 (1 : Fin 5)]
    exact law 0 2 3 5
  · rw [middle_bit e 1 (2 : Fin 5), middle_bit e 2 (2 : Fin 5), middle_bit e 5 (2 : Fin 5)]
    exact law 0 2 3 6
  · rw [middle_bit e 1 (3 : Fin 5), middle_bit e 2 (3 : Fin 5), middle_bit e 5 (3 : Fin 5)]
    exact law 0 2 3 7
  · rw [middle_bit e 1 (4 : Fin 5), middle_bit e 2 (4 : Fin 5), middle_bit e 5 (4 : Fin 5)]
    exact law 0 2 3 8
  · rw [middle_bit e 3 (0 : Fin 5), middle_bit e 4 (0 : Fin 5), middle_bit e 5 (0 : Fin 5)]
    exact law 1 2 3 4
  · rw [middle_bit e 3 (1 : Fin 5), middle_bit e 4 (1 : Fin 5), middle_bit e 5 (1 : Fin 5)]
    exact law 1 2 3 5
  · rw [middle_bit e 3 (2 : Fin 5), middle_bit e 4 (2 : Fin 5), middle_bit e 5 (2 : Fin 5)]
    exact law 1 2 3 6
  · rw [middle_bit e 3 (3 : Fin 5), middle_bit e 4 (3 : Fin 5), middle_bit e 5 (3 : Fin 5)]
    exact law 1 2 3 7
  · rw [middle_bit e 3 (4 : Fin 5), middle_bit e 4 (4 : Fin 5), middle_bit e 5 (4 : Fin 5)]
    exact law 1 2 3 8
  · exact law 0 1 2 3

def middleTotal (s0 s1 s2 s3 s4 s5 : Fin 32) := middleCost 0 s0 + middleCost 1 s1 + middleCost 2 s2 + middleCost 3 s3 + middleCost 4 s4 + middleCost 5 s5
abbrev MiddleGap (n : ℕ) := n = 353551860 ∨ 421538112 ≤ n

end W390WeightedBoundary
