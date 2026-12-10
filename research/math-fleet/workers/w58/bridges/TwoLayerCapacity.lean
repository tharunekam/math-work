import EndpointHybrid

/-! Canonical simultaneous-layer square capacity and scalar cubic support.
The geometric three-face averaging and unrestricted extremal theorem are
separate obligations. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers
open MathFleet.W58.EndpointHybrid

namespace MathFleet.W58.TwoLayerCapacity

variable {n : ℕ}

noncomputable def occBit (p : Prop) : ℕ := if p then 1 else 0

theorem bits_le_three (p q r s : Prop) (h : ¬ ((p ∧ q) ∧ (r ∧ s))) :
    occBit p + occBit q + occBit r + occBit s ≤ 3 := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    by_cases hs : s <;> simp_all [occBit]

theorem bits_le_one (p q : Prop) (h : ¬ (p ∧ q)) :
    occBit p + occBit q ≤ 1 := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp_all [occBit]

/-- The four actual parallel edge flags on a rooted coordinate square. -/
noncomputable def faceOcc (A : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) : ℕ :=
  occBit (A.Adj v (flip v i)) +
  occBit (A.Adj (flip v j) (flip (flip v j) i)) +
  occBit (A.Adj v (flip v j)) +
  occBit (A.Adj (flip v i) (flip (flip v i) j))

theorem faceOcc_le_three (A : SimpleGraph (Cube n)) (v : Cube n)
    {i j : Fin n} (hij : i ≠ j) (hf : ¬ cycleGraph 4 ⊑ A) :
    faceOcc A v i j ≤ 3 := by
  exact bits_le_three _ _ _ _ (no_full_pair A hf v hij)

/-- A vertex cover of the intersection, stated on canonical cube vertices. -/
def CommonCover (A B : SimpleGraph (Cube n)) (T : Finset (Cube n)) : Prop :=
  ∀ x y, A.Adj x y → B.Adj x y → x ∈ T ∨ y ∈ T

theorem common_cover_bit (A B : SimpleGraph (Cube n)) (T : Finset (Cube n))
    (hcover : CommonCover A B T) (x y : Cube n) (hx : x ∉ T) (hy : y ∉ T) :
    occBit (A.Adj x y) + occBit (B.Adj x y) ≤ 1 := by
  apply bits_le_one
  rintro ⟨ha, hb⟩
  rcases hcover x y ha hb with h | h
  · exact hx h
  · exact hy h

theorem faceOcc_pair_outside (A B : SimpleGraph (Cube n)) (T : Finset (Cube n))
    (hcover : CommonCover A B T) (v : Cube n) {i j : Fin n} (hij : i ≠ j)
    (h0 : v ∉ T) (hi : flip v i ∉ T) (hj : flip v j ∉ T)
    (hd : flip (flip v j) i ∉ T) :
    faceOcc A v i j + faceOcc B v i j ≤ 4 := by
  have hd' : flip (flip v i) j ∉ T := by
    simpa only [flip_comm v hij] using hd
  have h₁ := common_cover_bit A B T hcover v (flip v i) h0 hi
  have h₂ := common_cover_bit A B T hcover (flip v j) (flip (flip v j) i) hj hd
  have h₃ := common_cover_bit A B T hcover v (flip v j) h0 hj
  have h₄ := common_cover_bit A B T hcover (flip v i) (flip (flip v i) j) hi hd'
  unfold faceOcc
  omega

/-- The exact local capacity is four outside the omitted set, and six otherwise. -/
theorem pair_face_cap (A B : SimpleGraph (Cube n)) (T : Finset (Cube n))
    (hcover : CommonCover A B T) (v : Cube n) {i j : Fin n} (hij : i ≠ j)
    (hA : ¬ cycleGraph 4 ⊑ A) (hB : ¬ cycleGraph 4 ⊑ B) :
    faceOcc A v i j + faceOcc B v i j ≤
      if v ∉ T ∧ flip v i ∉ T ∧ flip v j ∉ T ∧ flip (flip v j) i ∉ T
      then 4 else 6 := by
  classical
  by_cases h : v ∉ T ∧ flip v i ∉ T ∧ flip v j ∉ T ∧ flip (flip v j) i ∉ T
  · rw [if_pos h]
    exact faceOcc_pair_outside A B T hcover v hij h.1 h.2.1 h.2.2.1 h.2.2.2
  · rw [if_neg h]
    exact Nat.add_le_add (faceOcc_le_three A v hij hA) (faceOcc_le_three B v hij hB)

/-- For a shore of a three-cube, twice its pair count minus twice its triple count. -/
def shorePenalty (k : ℕ) : ℕ := if k ≤ 1 then 0 else if k = 2 then 2 else 4

/-- The finite arithmetic once the two exceptional geometric cases are supplied. -/
theorem q3_penalty_arithmetic (a b e : ℕ) (ha : a ≤ 4) (hb : b ≤ 4)
    (hbudget : e ≤ 12 + 3 * (a + b)) (hmax : e ≤ 18)
    (htwo : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) → e ≤ 16)
    (hthree : (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) → e ≤ 17) :
    e + shorePenalty a + shorePenalty b ≤ 12 + 3 * (a + b) := by
  interval_cases a <;> interval_cases b <;> simp_all [shorePenalty] <;> omega

noncomputable def cubicPenalty (u : ℝ) : ℝ := u ^ 2 - (2 / 3 : ℝ) * u ^ 3

/-- The tangent to the cubic at any b at most one quarter supports it on [0,1]. -/
theorem cubic_tangent (u b : ℝ) (hu : u ≤ 1) (hb : b ≤ 1 / 4) :
    cubicPenalty b + (2*b - 2*b^2) * (u-b) ≤ cubicPenalty u := by
  have hnonneg : 0 ≤ 1 - (2 / 3 : ℝ) * (u + 2*b) := by linarith
  have hfactor : cubicPenalty u -
      (cubicPenalty b + (2*b - 2*b^2) * (u-b)) =
      (u-b)^2 * (1 - (2 / 3 : ℝ) * (u + 2*b)) := by
    unfold cubicPenalty
    ring
  apply sub_nonneg.mp
  rw [hfactor]
  exact mul_nonneg (sq_nonneg (u-b)) hnonneg

#print axioms bits_le_three
#print axioms bits_le_one
#print axioms faceOcc_le_three
#print axioms common_cover_bit
#print axioms faceOcc_pair_outside
#print axioms pair_face_cap
#print axioms q3_penalty_arithmetic
#print axioms cubic_tangent

end MathFleet.W58.TwoLayerCapacity
