
/-
Exact signed correlation on the four corners of one coordinate face.
Faces are defined by actual graph adjacency, with no density, regularity,
curvature, or optimality hypothesis. Only the no-full-face proof uses
absence of a four-cycle. Vertex averages count each unordered face four times.
-/

namespace MathFleet.W33.SignedFaceDefect

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open MathFleet.W33.DirectionalCurvature
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

def retained (H : SimpleGraph (Cube n)) (i : Fin n) (v : Cube n) : Prop :=
  H.Adj v (flipCube v i)

def emptyFace (H : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) : Prop :=
  ¬ retained H i v ∧ ¬ retained H j v ∧
    ¬ retained H i (flipCube v j) ∧ ¬ retained H j (flipCube v i)

def oppositeTwoFace (H : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) : Prop :=
  (retained H i v ∧ ¬ retained H j v ∧
    retained H i (flipCube v j) ∧ ¬ retained H j (flipCube v i)) ∨
  (¬ retained H i v ∧ retained H j v ∧
    ¬ retained H i (flipCube v j) ∧ retained H j (flipCube v i))

noncomputable def faceDefect (H : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) : ℝ :=
  (if emptyFace H v i j then (1 : ℝ) else 0) -
    (if oppositeTwoFace H v i j then (1 : ℝ) else 0)

noncomputable def pairDefectMean (H : SimpleGraph (Cube n)) (i j : Fin n) : ℝ :=
  (∑ v : Cube n, faceDefect H v i j) / (Fintype.card (Cube n) : ℝ)

def cornerSignProduct (s : Fin n → Cube n → ℝ) (v : Cube n) (i j : Fin n) : ℝ :=
  s i v * s j v

lemma four_corner_factorization (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    cornerSignProduct s v i j + cornerSignProduct s (flipCube v i) i j +
        cornerSignProduct s (flipCube v j) i j + cornerSignProduct s (opposite v i j) i j =
      (s i v + s i (flipCube v j)) * (s j v + s j (flipCube v i)) := by
  have hc : flipCube (flipCube v i) j = flipCube (flipCube v j) i :=
    OMA.R_Erdos86_erdos_86_R2.flip_comm v hij
  have hoi : s i (opposite v i j) = s i (flipCube v j) := by
    change s i (flipCube (flipCube v i) j) = s i (flipCube v j)
    rw [hc, hsym i (flipCube v j)]
  have hoj : s j (opposite v i j) = s j (flipCube v i) :=
    hsym j (flipCube v i)
  unfold cornerSignProduct
  rw [hoi, hoj, hsym i v, hsym j v]
  ring

lemma four_edge_indicator_identity (a b c d : Prop)
    (hfull : ¬ (a ∧ b ∧ c ∧ d)) :
    ((if a then (1 : ℝ) else -1) + (if c then 1 else -1)) *
        ((if b then 1 else -1) + (if d then 1 else -1)) =
      4 * ((if ¬ a ∧ ¬ b ∧ ¬ c ∧ ¬ d then (1 : ℝ) else 0) -
        (if (a ∧ ¬ b ∧ c ∧ ¬ d) ∨ (¬ a ∧ b ∧ ¬ c ∧ d) then (1 : ℝ) else 0)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [ha, hb, hc, hd] <;> norm_num

lemma retained_face_not_full (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    ¬ (retained H i v ∧ retained H j v ∧
      retained H i (flipCube v j) ∧ retained H j (flipCube v i)) := by
  rintro ⟨ha, hb, hc, hd⟩
  exact face_signs_not_all_one H hfree v hij
    ⟨(edgeSign_eq_one_iff H i v).2 ha,
      (edgeSign_eq_one_iff H j (flipCube v i)).2 hd,
      (edgeSign_eq_one_iff H i (flipCube v j)).2 hc,
      (edgeSign_eq_one_iff H j v).2 hb⟩

theorem four_corner_edgeSign_eq_four_defect (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    cornerSignProduct (edgeSign H) v i j + cornerSignProduct (edgeSign H) (flipCube v i) i j +
        cornerSignProduct (edgeSign H) (flipCube v j) i j +
        cornerSignProduct (edgeSign H) (opposite v i j) i j =
      4 * faceDefect H v i j := by
  rw [four_corner_factorization (edgeSign H) (edgeSign_symm H) v hij]
  have hn := retained_face_not_full H hfree v hij
  unfold retained at hn
  by_cases ha : H.Adj v (flipCube v i) <;> by_cases hb : H.Adj v (flipCube v j) <;>
    by_cases hc : H.Adj (flipCube v j) (flipCube (flipCube v j) i) <;>
    by_cases hd : H.Adj (flipCube v i) (flipCube (flipCube v i) j) <;>
    simp_all [edgeSign, faceDefect, emptyFace, oppositeTwoFace, retained, ha, hb, hc, hd] <;> norm_num

theorem four_corner_average_eq_defect (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    (cornerSignProduct (edgeSign H) v i j + cornerSignProduct (edgeSign H) (flipCube v i) i j +
        cornerSignProduct (edgeSign H) (flipCube v j) i j +
        cornerSignProduct (edgeSign H) (opposite v i j) i j) / 4 =
      faceDefect H v i j := by
  rw [four_corner_edgeSign_eq_four_defect H hfree v hij]
  ring

theorem sum_edgeSign_product_eq_sum_faceDefect (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) {i j : Fin n} (hij : i ≠ j) :
    (∑ v : Cube n, edgeSign H i v * edgeSign H j v) =
      ∑ v : Cube n, faceDefect H v i j := by
  let f : Cube n → ℝ := fun v => cornerSignProduct (edgeSign H) v i j
  have hfour :
      4 * (∑ v : Cube n, f v) = 4 * ∑ v : Cube n, faceDefect H v i j := by
    calc
      _ = ∑ v : Cube n,
          (f v + f (flipCube v i) + f (flipCube v j) + f (opposite v i j)) := by
        simp only [Finset.sum_add_distrib]
        rw [OMA.R_Erdos86_erdos_86_R2.sum_flip i f,
          OMA.R_Erdos86_erdos_86_R2.sum_flip j f, sum_opposite i j f]
        ring
      _ = ∑ v : Cube n, 4 * faceDefect H v i j := by
        apply Finset.sum_congr rfl
        intro v _
        exact four_corner_edgeSign_eq_four_defect H hfree v hij
      _ = _ := by rw [Finset.mul_sum]
  change (∑ v : Cube n, f v) = (∑ v : Cube n, faceDefect H v i j)
  linarith only [hfour]

theorem mean_edgeSign_product_eq_pairDefectMean (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) {i j : Fin n} (hij : i ≠ j) :
    (∑ v : Cube n, edgeSign H i v * edgeSign H j v) /
        (Fintype.card (Cube n) : ℝ) = pairDefectMean H i j := by
  unfold pairDefectMean
  rw [sum_edgeSign_product_eq_sum_faceDefect H hfree hij]

theorem pairDefectMean_eq_empty_minus_opposite (H : SimpleGraph (Cube n)) (i j : Fin n) :
    pairDefectMean H i j =
      (∑ v : Cube n, if emptyFace H v i j then (1 : ℝ) else 0) /
          (Fintype.card (Cube n) : ℝ) -
        (∑ v : Cube n, if oppositeTwoFace H v i j then (1 : ℝ) else 0) /
          (Fintype.card (Cube n) : ℝ) := by
  simp only [pairDefectMean, faceDefect, Finset.sum_sub_distrib, sub_div]

end MathFleet.W33.SignedFaceDefect
