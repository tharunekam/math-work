import W390AcceptedRestricted
import W390BlowupCounts

/-! Exact first moment of the one-edge four-sets pulled back to six iid slots. -/

namespace W390DefectExpectation

open scoped BigOperators

/-- Each host four-set has four factorial orderings, also when the ambient host is small. -/
theorem sum_four_images {n : ℕ} (B : Finset (Finset (Fin n)))
    (hB : ∀ T ∈ B, T.card = 4) :
    (∑ r : Fin 4 → Fin n, if Finset.univ.image r ∈ B then 1 else 0) = 24 * B.card := by
  classical
  calc
    _ = ∑ r : Fin 4 → Fin n, ∑ T ∈ B, if Finset.univ.image r = T then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      simp
    _ = ∑ T ∈ B, ∑ r : Fin 4 → Fin n, if Finset.univ.image r = T then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ _T ∈ B, 24 := by
      apply Finset.sum_congr rfl
      intro T hT
      have hc := W251EdgeAverage.card_maps_with_image T (hB T hT)
      rw [← Finset.sum_filter]
      simp [hc, Nat.factorial]
    _ = _ := by simp [Nat.mul_comm]

/-- Repeated host labels cannot create a one-edge quartet on four distinct slots. -/
theorem four_pull_one {n : ℕ} (s : Fin 4 → Fin n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    (W390Clone.pull s G).card = 1 ↔ Finset.univ.image s ∈ W390.singleFour G := by
  let U : Finset (Fin 4) := Finset.univ
  have hU : U.card = 4 := by simp [U]
  have whole : (W390Clone.pull s G).hypergraphInduce U = W390Clone.pull s G := by
    ext e
    simp [U, Finset.hypergraphInduce]
  have zone : U ∈ W390.singleFour (W390Clone.pull s G) ↔ (W390Clone.pull s G).card = 1 := by
    rw [W390.mem_singleFour, whole, and_iff_right hU]
  rw [← zone, W390BlowupCounts.mem_single_pull s G hG U]
  constructor
  · exact And.right
  · intro h
    have four := (W390.mem_singleFour.mp h).1
    exact ⟨Finset.card_image_iff.mp (four.trans hU.symm), h⟩

/-- The one-edge probability among four iid slots equals the normalized count
of actual four-subsets, also for hosts of order below four. -/
theorem four_slot_single_mean {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    W251Sampling.extensionAverage 4 n
      (fun s => if (W390Clone.pull s G).card = 1 then (1 : ℝ) else 0) =
        24 * ((W390.singleFour G).card : ℝ) / (n : ℝ)^4 := by
  have natural := sum_four_images (W390.singleFour G) (fun T hT => (W390.mem_singleFour.mp hT).1)
  have eq : (∑ s : Fin 4 → Fin n, if (W390Clone.pull s G).card = 1 then (1 : ℝ) else 0) =
      24 * ((W390.singleFour G).card : ℝ) := by
    calc
      _ = ∑ s : Fin 4 → Fin n, ((if Finset.univ.image s ∈ W390.singleFour G then 1 else 0 : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases one : (W390Clone.pull s G).card = 1
        · simp only [if_pos one, if_pos ((four_pull_one s G hG).mp one), Nat.cast_one]
        · simp only [if_neg one, if_neg (fun h => one ((four_pull_one s G hG).mpr h)), Nat.cast_zero]
      _ = _ := by exact_mod_cast natural
  rw [W251Sampling.extensionAverage, eq]

/-- Read four specified slots in an arbitrary order and retain the two unused slots. -/
private def splitSlots {n : ℕ} (Q : Finset (Fin 6)) (e : ↥Q ≃ Fin 4) :
    (Fin 6 → Fin n) ≃ (Fin 4 → Fin n) × (↥(Qᶜ) → Fin n) where
  toFun s := (fun i => s (e.symm i).val, fun i => s i.val)
  invFun p i := if h : i ∈ Q then p.1 (e ⟨i, h⟩) else p.2 ⟨i, Finset.mem_compl.mpr h⟩
  left_inv s := by
    funext i
    by_cases hi : i ∈ Q <;> simp [hi]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [(e.symm i).property]
    · funext i
      simp [Finset.mem_compl.mp i.property]

private theorem sum_from_slots {n : ℕ} (B : Finset (Finset (Fin n)))
    (hB : ∀ T ∈ B, T.card = 4) (Q : Finset (Fin 6)) (hQ : Q.card = 4) :
    (∑ s : Fin 6 → Fin n, if Q.image s ∈ B then 1 else 0) = n ^ 2 * (24 * B.card) := by
  classical
  let e : ↥Q ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hQ)
  let E := splitSlots (n := n) Q e
  let test (r : Fin 4 → Fin n) : ℕ := if Finset.univ.image r ∈ B then 1 else 0
  have image_eq (s : Fin 6 → Fin n) : Finset.univ.image (E s).1 = Q.image s := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(e.symm i).val, (e.symm i).property, hi⟩
    · intro hx
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨e ⟨i, hi⟩, Finset.mem_univ _, ?_⟩
      change s (e.symm (e ⟨i, hi⟩)).val = x
      simpa only [e.symm_apply_apply] using hix
  have hC : Fintype.card ↥(Qᶜ) = 2 := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hQ]
  calc
    _ = ∑ s : Fin 6 → Fin n, test (E s).1 := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [test, image_eq]
    _ = ∑ p : (Fin 4 → Fin n) × (↥(Qᶜ) → Fin n), test p.1 :=
      E.sum_comp (fun p => test p.1)
    _ = n ^ 2 * ∑ r : Fin 4 → Fin n, test r := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        hC, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_id]
    _ = _ := congrArg (fun z => n ^ 2 * z) (sum_four_images B hB)

/-- Count pairs of a six-slot map and an induced one-edge quartet of its pullback.
Repeated host labels in a quartet contribute zero. -/
theorem sum_single_pull {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    (∑ s : Fin 6 → Fin n, (W390.singleFour (W390Clone.pull s G)).card) =
      15 * n ^ 2 * (24 * (W390.singleFour G).card) := by
  classical
  let B := W390.singleFour G
  let Qs := (Finset.univ : Finset (Fin 6)).powersetCard 4
  have hB (T) (hT : T ∈ B) : T.card = 4 := (W390.mem_singleFour.mp hT).1
  have hQs : Qs.card = 15 := by
    simpa only [Qs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
      (show (6 : ℕ).choose 4 = 15 by decide)
  have per (s : Fin 6 → Fin n) :
      (W390.singleFour (W390Clone.pull s G)).card =
        ∑ Q ∈ Qs, if Q.image s ∈ B then 1 else 0 := by
    have eq : W390.singleFour (W390Clone.pull s G) = Qs.filter (fun Q => Q.image s ∈ B) := by
      ext Q
      rw [W390BlowupCounts.mem_single_pull s G hG Q, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hm⟩
        exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injOn hi).symm.trans (hB _ hm)⟩, hm⟩
      · rintro ⟨hQ, hm⟩
        exact ⟨Finset.card_image_iff.mp
          ((hB _ hm).trans (Finset.mem_powersetCard.mp hQ).2.symm), hm⟩
    rw [eq, ← Finset.sum_filter]
    simp
  calc
    _ = ∑ s : Fin 6 → Fin n, ∑ Q ∈ Qs, if Q.image s ∈ B then 1 else 0 :=
      Finset.sum_congr rfl (fun s _ => per s)
    _ = ∑ Q ∈ Qs, ∑ s : Fin 6 → Fin n, if Q.image s ∈ B then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ _Q ∈ Qs, n ^ 2 * (24 * B.card) :=
      Finset.sum_congr rfl (fun Q hQ => sum_from_slots B hB Q (Finset.mem_powersetCard.mp hQ).2)
    _ = _ := by simp [hQs, Nat.mul_assoc, B]

/-- Exact iid mean for all nonempty hosts, in the same averaging convention as H1's score. -/
theorem mean_single_pull {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    W251Sampling.extensionAverage 6 n
      (fun s => ((W390.singleFour (W390Clone.pull s G)).card : ℝ)) =
        15 * 24 * ((W390.singleFour G).card : ℝ) / (n : ℝ) ^ 4 := by
  have sum : (∑ s : Fin 6 → Fin n, ((W390.singleFour (W390Clone.pull s G)).card : ℝ)) =
      15 * (n : ℝ) ^ 2 * (24 * ((W390.singleFour G).card : ℝ)) := by
    exact_mod_cast sum_single_pull G hG
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [W251Sampling.extensionAverage, sum]
  field_simp [hn']

end W390DefectExpectation
