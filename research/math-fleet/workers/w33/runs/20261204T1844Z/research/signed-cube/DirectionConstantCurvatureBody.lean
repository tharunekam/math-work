
/-!
# Square-free graphs with direction-constant face curvature

The explicit curvature hypothesis allows either sign separately for each
coordinate pair, but requires that sign to be independent of the cube
translate. No assertion is made that arbitrary square-free graphs or
their edge-count maximizers have this property.
-/

namespace MathFleet.W33.DirectionalCurvature

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

def DirectionConstant (s : Fin n → Cube n → ℝ) : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ (v w : Cube n),
    faceProduct s v i j = faceProduct s w i j

lemma edgeSign_eq_one_iff (H : SimpleGraph (Cube n)) (i : Fin n) (v : Cube n) :
    edgeSign H i v = 1 ↔ H.Adj v (flipCube v i) := by
  by_cases h : H.Adj v (flipCube v i) <;> norm_num [edgeSign, h]

lemma face_signs_not_all_one (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    ¬ (edgeSign H i v = 1 ∧ edgeSign H j (flipCube v i) = 1 ∧
       edgeSign H i (flipCube v j) = 1 ∧ edgeSign H j v = 1) := by
  rintro ⟨ha, hb, hc, hd⟩
  have ha' := (edgeSign_eq_one_iff H i v).mp ha
  have hb' := (edgeSign_eq_one_iff H j (flipCube v i)).mp hb
  have hc' := (edgeSign_eq_one_iff H i (flipCube v j)).mp hc
  have hd' := (edgeSign_eq_one_iff H j v).mp hd
  have hcomm : flipCube (flipCube v i) j = flipCube (flipCube v j) i :=
    OMA.R_Erdos86_erdos_86_R2.flip_comm v hij
  apply OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfree v hij
  refine ⟨ha', hb', ?_, hd'.symm⟩
  simpa only [hcomm] using hc'.symm

lemma four_sign_sum_le (a b c d : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hd : d ^ 2 = 1)
    (hfull : ¬ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1)) :
    a + b + c + d ≤ 2 * (if a * b * c * d = 1 then 0 else 1) := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hc with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hd with rfl | rfl <;>
    norm_num at hfull <;> norm_num

lemma edgeSign_face_sum_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    edgeSign H i v + edgeSign H j (flipCube v i) +
      edgeSign H i (flipCube v j) + edgeSign H j v ≤
        2 * (1 - (if evenPair (edgeSign H) v i j then (1 : ℝ) else 0)) := by
  have h := four_sign_sum_le (edgeSign H i v) (edgeSign H j (flipCube v i))
    (edgeSign H i (flipCube v j)) (edgeSign H j v)
    (edgeSign_sq H i v) (edgeSign_sq H j (flipCube v i))
    (edgeSign_sq H i (flipCube v j)) (edgeSign_sq H j v)
    (face_signs_not_all_one H hfree v hij)
  change edgeSign H i v + edgeSign H j (flipCube v i) +
    edgeSign H i (flipCube v j) + edgeSign H j v ≤
      2 * (if faceProduct (edgeSign H) v i j = 1 then 0 else 1) at h
  by_cases hp : faceProduct (edgeSign H) v i j = 1 <;>
    simpa [evenPair, hij, hp] using h

theorem signMean_add_le_odd_fraction (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) {i j : Fin n} (hij : i ≠ j) :
    signMean (edgeSign H) i + signMean (edgeSign H) j ≤
      1 - evenFraction (edgeSign H) i j := by
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (Cube n) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hsum :
      2 * ((∑ v : Cube n, edgeSign H i v) + (∑ v : Cube n, edgeSign H j v)) ≤
        2 * (N - (∑ v : Cube n, if evenPair (edgeSign H) v i j then (1 : ℝ) else 0)) := by
    calc
      _ = ∑ v : Cube n,
          (edgeSign H i v + edgeSign H j (flipCube v i) +
            edgeSign H i (flipCube v j) + edgeSign H j v) := by
        simp only [Finset.sum_add_distrib]
        rw [OMA.R_Erdos86_erdos_86_R2.sum_flip i (fun v => edgeSign H j v),
          OMA.R_Erdos86_erdos_86_R2.sum_flip j (fun v => edgeSign H i v)]
        ring
      _ ≤ ∑ v : Cube n,
          2 * (1 - (if evenPair (edgeSign H) v i j then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun v _ => edgeSign_face_sum_le H hfree v hij
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        simp [N]
  have hraw :
      (∑ v : Cube n, edgeSign H i v) + (∑ v : Cube n, edgeSign H j v) ≤
        N - (∑ v : Cube n, if evenPair (edgeSign H) v i j then (1 : ℝ) else 0) := by
    linarith
  calc
    _ = ((∑ v : Cube n, edgeSign H i v) + (∑ v : Cube n, edgeSign H j v)) / N := by
      simp only [signMean, add_div, N]
    _ ≤ (N - (∑ v : Cube n,
        if evenPair (edgeSign H) v i j then (1 : ℝ) else 0)) / N :=
      div_le_div_of_nonneg_right hraw hN.le
    _ = 1 - evenFraction (edgeSign H) i j := by
      rw [sub_div, div_self (ne_of_gt hN)]
      rfl

lemma evenFraction_zero_or_one (s : Fin n → Cube n → ℝ)
    (hconstant : DirectionConstant s) (i j : Fin n) :
    evenFraction s i j = 0 ∨ evenFraction s i j = 1 := by
  by_cases hij : i = j
  · subst j
    exact Or.inl (evenFraction_self s i)
  · let v0 : Cube n := fun _ => false
    have hN : (0 : ℝ) < Fintype.card (Cube n) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
    by_cases h0 : faceProduct s v0 i j = 1
    · right
      have hp (v : Cube n) : faceProduct s v i j = 1 :=
        (hconstant i j hij v v0).trans h0
      simp [evenFraction, evenPair, hij, hp, ne_of_gt hN]
    · left
      have hp (v : Cube n) : faceProduct s v i j ≠ 1 := by
        rw [hconstant i j hij v v0]
        exact h0
      simp [evenFraction, evenPair, hij, hp]

lemma evenFraction_eq_zero_of_positive_means (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (hconstant : DirectionConstant (edgeSign H)) {i j : Fin n}
    (hi : 0 < signMean (edgeSign H) i) (hj : 0 < signMean (edgeSign H) j) :
    evenFraction (edgeSign H) i j = 0 := by
  by_cases hij : i = j
  · subst j
    exact evenFraction_self (edgeSign H) i
  · rcases evenFraction_zero_or_one (edgeSign H) hconstant i j with h0 | h1
    · exact h0
    · have h := signMean_add_le_odd_fraction H hfree hij
      rw [h1] at h
      linarith

theorem total_signMean_le_sqrt_of_directionConstant (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (hconstant : DirectionConstant (edgeSign H)) :
    (∑ i : Fin n, signMean (edgeSign H) i) ≤ Real.sqrt (n : ℝ) := by
  let I : Finset (Fin n) := Finset.univ.filter (fun i => 0 < signMean (edgeSign H) i)
  have hI (i : Fin n) : i ∈ I ↔ 0 < signMean (edgeSign H) i := by simp [I]
  have hpair :
      (∑ i ∈ I, ∑ j ∈ I, if i < j then evenFraction (edgeSign H) i j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have he := evenFraction_eq_zero_of_positive_means H hfree hconstant
      ((hI i).mp hi) ((hI j).mp hj)
    simp [he]
  have hbound := subset_sign_mean_sq_le (edgeSign H) (edgeSign_symm H) (edgeSign_sq H) I
  rw [hpair] at hbound
  simp only [mul_zero, add_zero] at hbound
  have hcard : I.card ≤ n := by
    calc
      I.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ I)
      _ = n := by simp
  have hcardR : (I.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hboundN : (∑ i ∈ I, signMean (edgeSign H) i) ^ 2 ≤ (n : ℝ) :=
    hbound.trans hcardR
  have hnonneg : 0 ≤ ∑ i ∈ I, signMean (edgeSign H) i :=
    Finset.sum_nonneg fun i hi => ((hI i).mp hi).le
  have hsum_le : (∑ i ∈ I, signMean (edgeSign H) i) ≤ Real.sqrt (n : ℝ) := by
    apply (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    _ ≤ ∑ i : Fin n, if i ∈ I then signMean (edgeSign H) i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ I
      · simp [hi]
      · simp only [hi, if_false]
        exact le_of_not_gt (fun h => hi ((hI i).mpr h))
    _ = ∑ i ∈ I, signMean (edgeSign H) i := Finset.sum_ite_mem_eq I _
    _ ≤ Real.sqrt (n : ℝ) := hsum_le

lemma sum_signMean_edgeSign (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) :
    (∑ i : Fin n, signMean (edgeSign H) i) =
      (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ)) /
        (Fintype.card (Cube n) : ℝ) := by
  unfold signMean
  rw [← Finset.sum_div, Finset.sum_comm, sum_edgeSign H hH]

theorem edge_count_le_directionConstant (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n)
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (hconstant : DirectionConstant (edgeSign H)) :
    (H.edgeSet.ncard : ℝ) ≤
      ((n : ℝ) + Real.sqrt (n : ℝ)) * (2 : ℝ) ^ n / 4 := by
  have h := total_signMean_le_sqrt_of_directionConstant H hfree hconstant
  rw [sum_signMean_edgeSign H hH] at h
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hdev := (div_le_iff₀ hN).mp h
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hdev
  linarith

end MathFleet.W33.DirectionalCurvature
