import W160Mask

namespace W160ExcludedSupports
open W160VegaRounding
open scoped BigOperators

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def slot : V → ℕ
  | .inl p => p.val
  | .inr t => 8 + t.val

def supported (m : ℕ) (w : V → ℝ) : Prop :=
  ∀ v, 0 < w v → m.testBit (slot v) = true

def excludedMasks : Array ℕ := #[54655, 54719, 54751, 54767, 54775, 54779, 54781, 54782, 65365, 65393, 65443, 65450, 65505]
private def independentMasks : Array ℕ := #[2360, 2416, 2528, 4615, 4739, 4801, 9223, 9230, 9244, 9272, 17027, 17089, 18544, 18656, 19136, 24590, 24604, 25095, 26680, 27136, 33136, 33248, 33806, 33820, 34104, 36995, 37057, 37312, 37895, 38144]

private def vertices (m : ℕ) : Finset V :=
  Finset.univ.filter (fun v => m.testBit (slot v) = true)

private theorem certified_independent : ∀ (k : Fin 30) (x : V), x ∈ vertices (independentMasks[k.val]!) →
    ∀ (y : V), y ∈ vertices (independentMasks[k.val]!) → ¬adj x y := by decide +kernel

structure Hypotheses (w : V → ℝ) : Prop where
  nonnegative : ∀ i, 0 ≤ w i
  normalized : (∑ i, w i) = 1
  core : 1/2 < ∑ p : Fin 8, w (.inl p)
  crown : w (.inr 0) + w (.inr 2) + w (.inr 4) + w (.inr 7) ≤
    w (.inr 1) + w (.inr 3) + w (.inr 5) + w (.inr 6)
  independent : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ z ∈ I, w z) < 2/5

private theorem sum_eight (f : Fin 8 → ℝ) : (∑ p, f p) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7))))))) := by
  simp [Fin.sum_univ_succ] <;> rfl

private theorem sum_vertices (f : V → ℝ) : (∑ i, f i) =
    (f (.inl (0 : Fin 8)) + (f (.inl (1 : Fin 8)) + (f (.inl (2 : Fin 8)) + (f (.inl (3 : Fin 8)) + (f (.inl (4 : Fin 8)) + (f (.inl (5 : Fin 8)) + (f (.inl (6 : Fin 8)) + (f (.inl (7 : Fin 8)))))))))) + (f (.inr (0 : Fin 8)) + (f (.inr (1 : Fin 8)) + (f (.inr (2 : Fin 8)) + (f (.inr (3 : Fin 8)) + (f (.inr (4 : Fin 8)) + (f (.inr (5 : Fin 8)) + (f (.inr (6 : Fin 8)) + (f (.inr (7 : Fin 8)))))))))) := by
  rw [Fintype.sum_sum_type, sum_eight, sum_eight]

private theorem independent_bound {w : V → ℝ} (h : Hypotheses w) (k : Fin 30) :
    (∑ v, if (independentMasks[k.val]!).testBit (slot v) = true then w v else 0) < 2/5 := by
  simpa only [vertices, Finset.sum_filter] using
    h.independent (vertices (independentMasks[k.val]!)) (certified_independent k)

private theorem zero_off {w : V → ℝ} (h : Hypotheses w) {m : ℕ} (cov : supported m w)
    (v : V) (off : m.testBit (slot v) = false) : w v = 0 := by
  refine le_antisymm ?_ (h.nonnegative v)
  apply le_of_not_gt
  intro hp
  simpa [off] using cov v hp

private theorem exclude_54655 (w : V → ℝ) (h : Hypotheses w) (cov : supported 54655 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have b0 := independent_bound h (0 : Fin 30)
  rw [sum_vertices] at b0
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) < 2/5 at b0
  have b3 := independent_bound h (3 : Fin 30)
  rw [sum_vertices] at b3
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b3
  have b11 := independent_bound h (11 : Fin 30)
  rw [sum_vertices] at b11
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b11
  have b12 := independent_bound h (12 : Fin 30)
  rw [sum_vertices] at b12
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b12
  have b15 := independent_bound h (15 : Fin 30)
  rw [sum_vertices] at b15
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b15
  have b17 := independent_bound h (17 : Fin 30)
  rw [sum_vertices] at b17
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b17
  have b18 := independent_bound h (18 : Fin 30)
  rw [sum_vertices] at b18
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b18
  have b22 := independent_bound h (22 : Fin 30)
  rw [sum_vertices] at b22
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b22
  have zero7 := zero_off h cov (.inl (7 : Fin 8)) (by decide +kernel)
  have zero9 := zero_off h cov (.inr (1 : Fin 8)) (by decide +kernel)
  have zero11 := zero_off h cov (.inr (3 : Fin 8)) (by decide +kernel)
  have zero13 := zero_off h cov (.inr (5 : Fin 8)) (by decide +kernel)
  linarith only [norm, h.crown, b0, b3, b11, b12, b15, b17, b18, b22, zero7, zero9, zero11, zero13]

private theorem exclude_54719 (w : V → ℝ) (h : Hypotheses w) (cov : supported 54719 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have b0 := independent_bound h (0 : Fin 30)
  rw [sum_vertices] at b0
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) < 2/5 at b0
  have b3 := independent_bound h (3 : Fin 30)
  rw [sum_vertices] at b3
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b3
  have b10 := independent_bound h (10 : Fin 30)
  rw [sum_vertices] at b10
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b10
  have b13 := independent_bound h (13 : Fin 30)
  rw [sum_vertices] at b13
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b13
  have b16 := independent_bound h (16 : Fin 30)
  rw [sum_vertices] at b16
  change (0 + (0 + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b16
  have b17 := independent_bound h (17 : Fin 30)
  rw [sum_vertices] at b17
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b17
  have b18 := independent_bound h (18 : Fin 30)
  rw [sum_vertices] at b18
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b18
  have b23 := independent_bound h (23 : Fin 30)
  rw [sum_vertices] at b23
  change (0 + (0 + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b23
  have zero6 := zero_off h cov (.inl (6 : Fin 8)) (by decide +kernel)
  have zero9 := zero_off h cov (.inr (1 : Fin 8)) (by decide +kernel)
  have zero11 := zero_off h cov (.inr (3 : Fin 8)) (by decide +kernel)
  have zero13 := zero_off h cov (.inr (5 : Fin 8)) (by decide +kernel)
  linarith only [norm, h.crown, b0, b3, b10, b13, b16, b17, b18, b23, zero6, zero9, zero11, zero13]

private theorem exclude_54751 (w : V → ℝ) (h : Hypotheses w) (cov : supported 54751 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have b10 := independent_bound h (10 : Fin 30)
  rw [sum_vertices] at b10
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b10
  have b11 := independent_bound h (11 : Fin 30)
  rw [sum_vertices] at b11
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b11
  have b12 := independent_bound h (12 : Fin 30)
  rw [sum_vertices] at b12
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b12
  have b15 := independent_bound h (15 : Fin 30)
  rw [sum_vertices] at b15
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b15
  have b16 := independent_bound h (16 : Fin 30)
  rw [sum_vertices] at b16
  change (0 + (0 + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b16
  have b20 := independent_bound h (20 : Fin 30)
  rw [sum_vertices] at b20
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b20
  have b23 := independent_bound h (23 : Fin 30)
  rw [sum_vertices] at b23
  change (0 + (0 + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b23
  have b25 := independent_bound h (25 : Fin 30)
  rw [sum_vertices] at b25
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b25
  have zero5 := zero_off h cov (.inl (5 : Fin 8)) (by decide +kernel)
  have zero9 := zero_off h cov (.inr (1 : Fin 8)) (by decide +kernel)
  have zero11 := zero_off h cov (.inr (3 : Fin 8)) (by decide +kernel)
  have zero13 := zero_off h cov (.inr (5 : Fin 8)) (by decide +kernel)
  linarith only [norm, h.crown, b10, b11, b12, b15, b16, b20, b23, b25, zero5, zero9, zero11, zero13, h.nonnegative (.inr (7 : Fin 8))]

private theorem exclude_54767 (w : V → ℝ) (h : Hypotheses w) (cov : supported 54767 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have b3 := independent_bound h (3 : Fin 30)
  rw [sum_vertices] at b3
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b3
  have b11 := independent_bound h (11 : Fin 30)
  rw [sum_vertices] at b11
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b11
  have b13 := independent_bound h (13 : Fin 30)
  rw [sum_vertices] at b13
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b13
  have b15 := independent_bound h (15 : Fin 30)
  rw [sum_vertices] at b15
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b15
  have b17 := independent_bound h (17 : Fin 30)
  rw [sum_vertices] at b17
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b17
  have b18 := independent_bound h (18 : Fin 30)
  rw [sum_vertices] at b18
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b18
  have b21 := independent_bound h (21 : Fin 30)
  rw [sum_vertices] at b21
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b21
  have b22 := independent_bound h (22 : Fin 30)
  rw [sum_vertices] at b22
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b22
  have zero4 := zero_off h cov (.inl (4 : Fin 8)) (by decide +kernel)
  have zero9 := zero_off h cov (.inr (1 : Fin 8)) (by decide +kernel)
  have zero11 := zero_off h cov (.inr (3 : Fin 8)) (by decide +kernel)
  have zero13 := zero_off h cov (.inr (5 : Fin 8)) (by decide +kernel)
  linarith only [norm, h.crown, b3, b11, b13, b15, b17, b18, b21, b22, zero4, zero9, zero11, zero13, h.nonnegative (.inr (7 : Fin 8))]

private theorem exclude_54775 (w : V → ℝ) (h : Hypotheses w) (cov : supported 54775 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have b3 := independent_bound h (3 : Fin 30)
  rw [sum_vertices] at b3
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b3
  have b6 := independent_bound h (6 : Fin 30)
  rw [sum_vertices] at b6
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (w (.inr (5 : Fin 8)) + (0 + (0)))))))) < 2/5 at b6
  have b10 := independent_bound h (10 : Fin 30)
  rw [sum_vertices] at b10
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b10
  have b12 := independent_bound h (12 : Fin 30)
  rw [sum_vertices] at b12
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b12
  have b13 := independent_bound h (13 : Fin 30)
  rw [sum_vertices] at b13
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b13
  have b16 := independent_bound h (16 : Fin 30)
  rw [sum_vertices] at b16
  change (0 + (0 + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b16
  have b20 := independent_bound h (20 : Fin 30)
  rw [sum_vertices] at b20
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b20
  have zero3 := zero_off h cov (.inl (3 : Fin 8)) (by decide +kernel)
  have zero9 := zero_off h cov (.inr (1 : Fin 8)) (by decide +kernel)
  have zero11 := zero_off h cov (.inr (3 : Fin 8)) (by decide +kernel)
  have zero13 := zero_off h cov (.inr (5 : Fin 8)) (by decide +kernel)
  linarith only [norm, h.crown, b3, b6, b10, b12, b13, b16, b20, zero3, zero9, zero11, zero13]

private theorem exclude_54779 (w : V → ℝ) (h : Hypotheses w) (cov : supported 54779 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have b0 := independent_bound h (0 : Fin 30)
  rw [sum_vertices] at b0
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) < 2/5 at b0
  have b9 := independent_bound h (9 : Fin 30)
  rw [sum_vertices] at b9
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (w (.inr (5 : Fin 8)) + (0 + (0)))))))) < 2/5 at b9
  have b10 := independent_bound h (10 : Fin 30)
  rw [sum_vertices] at b10
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b10
  have b11 := independent_bound h (11 : Fin 30)
  rw [sum_vertices] at b11
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b11
  have b12 := independent_bound h (12 : Fin 30)
  rw [sum_vertices] at b12
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b12
  have b15 := independent_bound h (15 : Fin 30)
  rw [sum_vertices] at b15
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b15
  have b25 := independent_bound h (25 : Fin 30)
  rw [sum_vertices] at b25
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b25
  have zero2 := zero_off h cov (.inl (2 : Fin 8)) (by decide +kernel)
  have zero9 := zero_off h cov (.inr (1 : Fin 8)) (by decide +kernel)
  have zero11 := zero_off h cov (.inr (3 : Fin 8)) (by decide +kernel)
  have zero13 := zero_off h cov (.inr (5 : Fin 8)) (by decide +kernel)
  linarith only [norm, h.crown, b0, b9, b10, b11, b12, b15, b25, zero2, zero9, zero11, zero13]

private theorem exclude_54781 (w : V → ℝ) (h : Hypotheses w) (cov : supported 54781 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have b9 := independent_bound h (9 : Fin 30)
  rw [sum_vertices] at b9
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (w (.inr (5 : Fin 8)) + (0 + (0)))))))) < 2/5 at b9
  have b11 := independent_bound h (11 : Fin 30)
  rw [sum_vertices] at b11
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b11
  have b13 := independent_bound h (13 : Fin 30)
  rw [sum_vertices] at b13
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b13
  have b16 := independent_bound h (16 : Fin 30)
  rw [sum_vertices] at b16
  change (0 + (0 + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b16
  have b17 := independent_bound h (17 : Fin 30)
  rw [sum_vertices] at b17
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b17
  have zero1 := zero_off h cov (.inl (1 : Fin 8)) (by decide +kernel)
  have zero9 := zero_off h cov (.inr (1 : Fin 8)) (by decide +kernel)
  have zero11 := zero_off h cov (.inr (3 : Fin 8)) (by decide +kernel)
  have zero13 := zero_off h cov (.inr (5 : Fin 8)) (by decide +kernel)
  linarith only [norm, h.crown, b9, b11, b13, b16, b17, zero1, zero9, h.nonnegative (.inr (2 : Fin 8)), zero11, zero13]

private theorem exclude_54782 (w : V → ℝ) (h : Hypotheses w) (cov : supported 54782 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have b4 := independent_bound h (4 : Fin 30)
  rw [sum_vertices] at b4
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b4
  have b10 := independent_bound h (10 : Fin 30)
  rw [sum_vertices] at b10
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b10
  have b12 := independent_bound h (12 : Fin 30)
  rw [sum_vertices] at b12
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b12
  have b13 := independent_bound h (13 : Fin 30)
  rw [sum_vertices] at b13
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b13
  have b15 := independent_bound h (15 : Fin 30)
  rw [sum_vertices] at b15
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b15
  have b16 := independent_bound h (16 : Fin 30)
  rw [sum_vertices] at b16
  change (0 + (0 + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (0 + (0 + (0)))))))) + (0 + (0 + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b16
  have b20 := independent_bound h (20 : Fin 30)
  rw [sum_vertices] at b20
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b20
  have b22 := independent_bound h (22 : Fin 30)
  rw [sum_vertices] at b22
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b22
  have zero0 := zero_off h cov (.inl (0 : Fin 8)) (by decide +kernel)
  have zero9 := zero_off h cov (.inr (1 : Fin 8)) (by decide +kernel)
  have zero11 := zero_off h cov (.inr (3 : Fin 8)) (by decide +kernel)
  have zero13 := zero_off h cov (.inr (5 : Fin 8)) (by decide +kernel)
  linarith only [norm, h.crown, b4, b10, b12, b13, b15, b16, b20, b22, zero0, zero9, zero11, zero13, h.nonnegative (.inr (7 : Fin 8))]

private theorem exclude_65365 (w : V → ℝ) (h : Hypotheses w) (cov : supported 65365 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have heavy := h.core
  rw [sum_eight] at heavy
  have b1 := independent_bound h (1 : Fin 30)
  rw [sum_vertices] at b1
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) < 2/5 at b1
  have b5 := independent_bound h (5 : Fin 30)
  rw [sum_vertices] at b5
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b5
  have b8 := independent_bound h (8 : Fin 30)
  rw [sum_vertices] at b8
  change (0 + (0 + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (w (.inr (5 : Fin 8)) + (0 + (0)))))))) < 2/5 at b8
  have b12 := independent_bound h (12 : Fin 30)
  rw [sum_vertices] at b12
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b12
  have b17 := independent_bound h (17 : Fin 30)
  rw [sum_vertices] at b17
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b17
  have b20 := independent_bound h (20 : Fin 30)
  rw [sum_vertices] at b20
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b20
  have b28 := independent_bound h (28 : Fin 30)
  rw [sum_vertices] at b28
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b28
  have zero1 := zero_off h cov (.inl (1 : Fin 8)) (by decide +kernel)
  have zero3 := zero_off h cov (.inl (3 : Fin 8)) (by decide +kernel)
  have zero5 := zero_off h cov (.inl (5 : Fin 8)) (by decide +kernel)
  have zero7 := zero_off h cov (.inl (7 : Fin 8)) (by decide +kernel)
  linarith only [norm, heavy, b1, b5, b8, b12, b17, b20, b28, zero1, zero3, zero5, zero7]

private theorem exclude_65393 (w : V → ℝ) (h : Hypotheses w) (cov : supported 65393 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have heavy := h.core
  rw [sum_eight] at heavy
  have b1 := independent_bound h (1 : Fin 30)
  rw [sum_vertices] at b1
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) < 2/5 at b1
  have b5 := independent_bound h (5 : Fin 30)
  rw [sum_vertices] at b5
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b5
  have b9 := independent_bound h (9 : Fin 30)
  rw [sum_vertices] at b9
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (w (.inr (5 : Fin 8)) + (0 + (0)))))))) < 2/5 at b9
  have b12 := independent_bound h (12 : Fin 30)
  rw [sum_vertices] at b12
  change (0 + (0 + (0 + (0 + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b12
  have b17 := independent_bound h (17 : Fin 30)
  rw [sum_vertices] at b17
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b17
  have b24 := independent_bound h (24 : Fin 30)
  rw [sum_vertices] at b24
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b24
  have b26 := independent_bound h (26 : Fin 30)
  rw [sum_vertices] at b26
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b26
  have b28 := independent_bound h (28 : Fin 30)
  rw [sum_vertices] at b28
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b28
  have zero1 := zero_off h cov (.inl (1 : Fin 8)) (by decide +kernel)
  have zero2 := zero_off h cov (.inl (2 : Fin 8)) (by decide +kernel)
  have zero3 := zero_off h cov (.inl (3 : Fin 8)) (by decide +kernel)
  have zero7 := zero_off h cov (.inl (7 : Fin 8)) (by decide +kernel)
  linarith only [norm, heavy, b1, b5, b9, b12, b17, b24, b26, b28, zero1, zero2, zero3, zero7]

private theorem exclude_65443 (w : V → ℝ) (h : Hypotheses w) (cov : supported 65443 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have heavy := h.core
  rw [sum_eight] at heavy
  have b2 := independent_bound h (2 : Fin 30)
  rw [sum_vertices] at b2
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) < 2/5 at b2
  have b4 := independent_bound h (4 : Fin 30)
  rw [sum_vertices] at b4
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b4
  have b6 := independent_bound h (6 : Fin 30)
  rw [sum_vertices] at b6
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (w (.inr (5 : Fin 8)) + (0 + (0)))))))) < 2/5 at b6
  have b13 := independent_bound h (13 : Fin 30)
  rw [sum_vertices] at b13
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b13
  have b17 := independent_bound h (17 : Fin 30)
  rw [sum_vertices] at b17
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b17
  have b18 := independent_bound h (18 : Fin 30)
  rw [sum_vertices] at b18
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b18
  have b21 := independent_bound h (21 : Fin 30)
  rw [sum_vertices] at b21
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b21
  have b24 := independent_bound h (24 : Fin 30)
  rw [sum_vertices] at b24
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b24
  have b28 := independent_bound h (28 : Fin 30)
  rw [sum_vertices] at b28
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b28
  have zero2 := zero_off h cov (.inl (2 : Fin 8)) (by decide +kernel)
  have zero3 := zero_off h cov (.inl (3 : Fin 8)) (by decide +kernel)
  have zero4 := zero_off h cov (.inl (4 : Fin 8)) (by decide +kernel)
  have zero6 := zero_off h cov (.inl (6 : Fin 8)) (by decide +kernel)
  linarith only [norm, heavy, b2, b4, b6, b13, b17, b18, b21, b24, b28, zero2, zero3, zero4, zero6]

private theorem exclude_65450 (w : V → ℝ) (h : Hypotheses w) (cov : supported 65450 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have heavy := h.core
  rw [sum_eight] at heavy
  have b2 := independent_bound h (2 : Fin 30)
  rw [sum_vertices] at b2
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) < 2/5 at b2
  have b4 := independent_bound h (4 : Fin 30)
  rw [sum_vertices] at b4
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b4
  have b7 := independent_bound h (7 : Fin 30)
  rw [sum_vertices] at b7
  change (0 + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (w (.inl (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (w (.inr (5 : Fin 8)) + (0 + (0)))))))) < 2/5 at b7
  have b10 := independent_bound h (10 : Fin 30)
  rw [sum_vertices] at b10
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b10
  have b18 := independent_bound h (18 : Fin 30)
  rw [sum_vertices] at b18
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b18
  have b24 := independent_bound h (24 : Fin 30)
  rw [sum_vertices] at b24
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b24
  have b25 := independent_bound h (25 : Fin 30)
  rw [sum_vertices] at b25
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (7 : Fin 8)))))))))) + (0 + (0 + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b25
  have zero0 := zero_off h cov (.inl (0 : Fin 8)) (by decide +kernel)
  have zero2 := zero_off h cov (.inl (2 : Fin 8)) (by decide +kernel)
  have zero4 := zero_off h cov (.inl (4 : Fin 8)) (by decide +kernel)
  have zero6 := zero_off h cov (.inl (6 : Fin 8)) (by decide +kernel)
  linarith only [norm, heavy, b2, b4, b7, b10, b18, b24, b25, zero0, zero2, zero4, zero6]

private theorem exclude_65505 (w : V → ℝ) (h : Hypotheses w) (cov : supported 65505 w) : False := by
  have norm := h.normalized
  rw [sum_vertices] at norm
  have heavy := h.core
  rw [sum_eight] at heavy
  have b2 := independent_bound h (2 : Fin 30)
  rw [sum_vertices] at b2
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (0 + (0 + (0)))))))) < 2/5 at b2
  have b5 := independent_bound h (5 : Fin 30)
  rw [sum_vertices] at b5
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (0)))))))) < 2/5 at b5
  have b6 := independent_bound h (6 : Fin 30)
  rw [sum_vertices] at b6
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (w (.inr (5 : Fin 8)) + (0 + (0)))))))) < 2/5 at b6
  have b11 := independent_bound h (11 : Fin 30)
  rw [sum_vertices] at b11
  change (w (.inl (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (0 + (w (.inr (1 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b11
  have b18 := independent_bound h (18 : Fin 30)
  rw [sum_vertices] at b18
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (0 + (0 + (0 + (w (.inr (3 : Fin 8)) + (0 + (w (.inr (5 : Fin 8)) + (w (.inr (6 : Fin 8)) + (0)))))))) < 2/5 at b18
  have b21 := independent_bound h (21 : Fin 30)
  rw [sum_vertices] at b21
  change (0 + (0 + (0 + (0 + (0 + (w (.inl (5 : Fin 8)) + (w (.inl (6 : Fin 8)) + (w (.inl (7 : Fin 8)))))))))) + (w (.inr (0 : Fin 8)) + (0 + (0 + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b21
  have b24 := independent_bound h (24 : Fin 30)
  rw [sum_vertices] at b24
  change (0 + (0 + (0 + (w (.inl (3 : Fin 8)) + (w (.inl (4 : Fin 8)) + (w (.inl (5 : Fin 8)) + (0 + (0)))))))) + (w (.inr (0 : Fin 8)) + (0 + (w (.inr (2 : Fin 8)) + (0 + (0 + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b24
  have b28 := independent_bound h (28 : Fin 30)
  rw [sum_vertices] at b28
  change (w (.inl (0 : Fin 8)) + (w (.inl (1 : Fin 8)) + (w (.inl (2 : Fin 8)) + (0 + (0 + (0 + (0 + (0)))))))) + (0 + (0 + (w (.inr (2 : Fin 8)) + (0 + (w (.inr (4 : Fin 8)) + (0 + (0 + (w (.inr (7 : Fin 8)))))))))) < 2/5 at b28
  have zero1 := zero_off h cov (.inl (1 : Fin 8)) (by decide +kernel)
  have zero2 := zero_off h cov (.inl (2 : Fin 8)) (by decide +kernel)
  have zero3 := zero_off h cov (.inl (3 : Fin 8)) (by decide +kernel)
  have zero4 := zero_off h cov (.inl (4 : Fin 8)) (by decide +kernel)
  linarith only [norm, heavy, b2, b5, b6, b11, b18, b21, b24, b28, zero1, zero2, zero3, zero4]

theorem impossible_on_registered_support (k : Fin 13) (w : V → ℝ) (h : Hypotheses w)
    (cov : supported (excludedMasks[k.val]!) w) : False := by
  fin_cases k
  · exact exclude_54655 w h cov
  · exact exclude_54719 w h cov
  · exact exclude_54751 w h cov
  · exact exclude_54767 w h cov
  · exact exclude_54775 w h cov
  · exact exclude_54779 w h cov
  · exact exclude_54781 w h cov
  · exact exclude_54782 w h cov
  · exact exclude_65365 w h cov
  · exact exclude_65393 w h cov
  · exact exclude_65443 w h cov
  · exact exclude_65450 w h cov
  · exact exclude_65505 w h cov

theorem registered_contradiction (k : Fin 13) (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hn : (∑ z, w z) = 1)
    (hcore : 1/2 < ∑ p : Fin 8, w (.inl p))
    (hcrown : w (.inr 0) + w (.inr 2) + w (.inr 4) + w (.inr 7) ≤
      w (.inr 1) + w (.inr 3) + w (.inr 5) + w (.inr 6))
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ z ∈ I, w z) < 2/5)
    (cov : supported (excludedMasks[k.val]!) w) : False :=
  impossible_on_registered_support k w ⟨hw, hn, hcore, hcrown, hind⟩ cov

end W160ExcludedSupports
