import W160Mask

/-! Fourteen independent sets bound the largest independent mass in terms of the core mass.
The 2025 seminar criterion of Bispo, Mendonça and Mota is 20/59 for this graph. -/
namespace W160HeavyIndependence
open scoped BigOperators
open W160VegaRounding
abbrev I := Fin 14

def masks : I → ℕ := ![2360, 2416, 2528, 4615, 4739, 4801, 9230, 9244, 19136, 25095, 26680, 34104, 37312, 37895]
def multiplicity : I → ℕ := ![1, 3, 3, 1, 3, 3, 3, 3, 6, 7, 7, 7, 6, 7]
def slot : V → ℕ
  | .inl p => p.val
  | .inr t => 8+t.val
def vertices (i : I) : Finset V := Finset.univ.filter (fun x => (masks i).testBit (slot x))
def onCore : V → Bool
  | .inl _ => true
  | .inr _ => false

theorem independent : ∀ i : I, ∀ x ∈ vertices i, ∀ y ∈ vertices i, ¬ adj x y := by decide +kernel
theorem total : (∑ i : I, multiplicity i) = 60 := by decide +kernel
theorem coverage : ∀ x : V, (∑ i : I, if x ∈ vertices i then multiplicity i else 0) =
    20 + if onCore x then 1 else 0 := by decide +kernel

theorem weighted_identity (w : V → ℝ) :
    (∑ i : I, (multiplicity i : ℝ) * ∑ x ∈ vertices i, w x) =
    20 * (∑ x, w x) + ∑ p : Fin 8, w (.inl p) := by
  have hout (i : I) : (∑ x ∈ vertices i, w x) =
      ∑ x : V, if x ∈ vertices i then w x else 0 := by
    have he : Finset.univ.filter (fun x => x ∈ vertices i) = vertices i := by ext z; simp
    rw [← Finset.sum_filter, he]
  have hcoord (x : V) : (∑ i : I, (multiplicity i : ℝ) * (if x ∈ vertices i then w x else 0)) =
      20 * w x + if onCore x then w x else 0 := by
    have hterm (i : I) : (multiplicity i : ℝ) * (if x ∈ vertices i then w x else 0) =
        ((if x ∈ vertices i then multiplicity i else 0 : ℕ) : ℝ) * w x := by
      by_cases h : x ∈ vertices i <;> simp [h]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Nat.cast_sum, coverage x]
    cases x <;> simp [onCore] <;> ring
  simp_rw [hout, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Fintype.sum_sum_type,onCore]

theorem exists_large_independent (w : V → ℝ) (hm : (∑ x, w x) = 1)
    (hc : 1/2 < ∑ p : Fin 8, w (.inl p)) :
    ∃ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ adj x y) ∧ 41/120 < ∑ x ∈ S, w x := by
  by_contra! h
  have hs (i : I) := h (vertices i) (independent i)
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ =>
    mul_le_mul_of_nonneg_left (hs i) (Nat.cast_nonneg (multiplicity i) : (0 : ℝ) ≤ _)
  have h60 : (∑ i : I, (multiplicity i : ℝ)) = 60 := by exact_mod_cast total
  rw [weighted_identity, hm, ← Finset.sum_mul, h60] at H
  linarith

end W160HeavyIndependence
