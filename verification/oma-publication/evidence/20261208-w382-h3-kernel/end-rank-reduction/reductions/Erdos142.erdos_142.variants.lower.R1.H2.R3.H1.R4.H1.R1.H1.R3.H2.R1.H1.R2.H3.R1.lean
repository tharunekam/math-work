import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

/-! Reflect the denser half to the left. Two overlapping 23-site end windows
separate the physical ranks. The rank-fourteen case has a checked finite matching certificate. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1

def H1 : Prop :=
  ∀ W : Finset ℕ, W ⊆ Finset.Icc 1 90 →
    (∀ a d : ℕ, 0 < d → (∀ j < 4, a+j*d ∈ W) → False) →
    (W.filter (fun i => i ≤ 45)).card = 23 →
    let first := (W.filter (fun i => i ≤ 23)).card
    let last := (W.filter (fun i => 23 ≤ i ∧ i ≤ 45)).card
    max first last ≤ 12 → (W.filter (fun i => ¬ i ≤ 45)).card ≤ 17

def H2 : Prop :=
  ∀ W : Finset ℕ, W ⊆ Finset.Icc 1 90 →
    (∀ a d : ℕ, 0 < d → (∀ j < 4, a+j*d ∈ W) → False) →
    (W.filter (fun i => i ≤ 45)).card = 23 →
    let first := (W.filter (fun i => i ≤ 23)).card
    let last := (W.filter (fun i => 23 ≤ i ∧ i ≤ 45)).card
    max first last = 13 → (W.filter (fun i => ¬ i ≤ 45)).card ≤ 17

def H3 : Prop :=
  ∀ W : Finset ℕ, W ⊆ Finset.Icc 1 90 →
    (∀ a d : ℕ, 0 < d → (∀ j < 4, a+j*d ∈ W) → False) →
    (W.filter (fun i => i ≤ 45)).card = 23 →
    let first := (W.filter (fun i => i ≤ 23)).card
    let last := (W.filter (fun i => 23 ≤ i ∧ i ≤ 45)).card
    14 ≤ max first last → (W.filter (fun i => ¬ i ≤ 45)).card ≤ 17

theorem no_terms {S : Finset ℕ} {k a d : ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hk : 1 < k) (hd : 0 < d) : ¬ ∀ i < k, a + i*d ∈ S := by
  intro hterms
  let f (i : ℕ) := a + i*d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hT : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hT⟩)

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2.H3 := by
  intro atTwelve atThirteen atFourteen T inside free
  have noT : ∀ a d : ℕ, 0 < d → (∀ j < 4, a+j*d ∈ T) → False :=
    fun a d hd => no_terms (S := T) (k := 4) (a := a) (d := d) free (by decide) hd
  have oriented (W : Finset ℕ) (within : W ⊆ Finset.Icc 1 90)
      (legal : ∀ a d : ℕ, 0 < d → (∀ j < 4, a+j*d ∈ W) → False)
      (left : (W.filter (fun i => i ≤ 45)).card = 23) :
      (W.filter (fun i => ¬ i ≤ 45)).card ≤ 17 := by
    let rank := max (W.filter (fun i => i ≤ 23)).card (W.filter (fun i => 23 ≤ i ∧ i ≤ 45)).card
    by_cases low : rank ≤ 12
    · exact atTwelve W within legal left low
    by_cases middle : rank = 13
    · exact atThirteen W within legal left middle
    exact atFourteen W within legal left (show 14 ≤ rank by omega)
  let A := (T.filter (fun i => i ≤ 45)).card
  let B := (T.filter (fun i => ¬ i ≤ 45)).card
  change max A B = 23 → min A B ≤ 17
  intro high
  rcases le_total B A with direct | other
  · rw [max_eq_left direct] at high
    rw [min_eq_right direct]
    exact oriented T inside noT high
  · rw [max_eq_right other] at high
    rw [min_eq_left other]
    let mirror := fun x : ℕ => 91-x
    let W := T.image mirror
    have within : W ⊆ Finset.Icc 1 90 := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have bound := Finset.mem_Icc.mp (inside hj)
      change 91-j ∈ Finset.Icc 1 90
      apply Finset.mem_Icc.mpr
      omega
    have back (x : ℕ) (hx : x ∈ W) : 91-x ∈ T := by
      obtain ⟨j,hj,hxj⟩ := Finset.mem_image.mp hx
      have bound := Finset.mem_Icc.mp (inside hj)
      change 91-j = x at hxj
      have : 91-x=j := by omega
      simpa only [this] using hj
    have legal : ∀ a d : ℕ, 0 < d → (∀ j < 4, a+j*d ∈ W) → False := by
      intro a d hd all
      have h0 := back _ (all 0 (by decide))
      have h1 := back _ (all 1 (by decide))
      have h2 := back _ (all 2 (by decide))
      have h3 := back _ (all 3 (by decide))
      have limit := (Finset.mem_Icc.mp (within (all 3 (by decide)))).2
      apply noT (91-(a+3*d)) d hd
      intro j hj
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · simpa using h3
      · convert h2 using 1 <;> omega
      · convert h1 using 1 <;> omega
      · convert h0 using 1 <;> omega
    have leftImage : W.filter (fun x => x ≤ 45) =
        (T.filter (fun i => ¬ i ≤ 45)).image mirror := by
      ext x
      simp only [W, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨j,hj,hx⟩,hsmall⟩
        have bd := Finset.mem_Icc.mp (inside hj)
        refine ⟨j,⟨hj,?_⟩,hx⟩
        change 91-j = x at hx
        omega
      · rintro ⟨j,⟨hj,hbig⟩,hx⟩
        refine ⟨⟨j,hj,hx⟩,?_⟩
        change 91-j = x at hx
        omega
    have rightImage : W.filter (fun x => ¬ x ≤ 45) =
        (T.filter (fun i => i ≤ 45)).image mirror := by
      ext x
      simp only [W, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨j,hj,hx⟩,hlarge⟩
        refine ⟨j,⟨hj,?_⟩,hx⟩
        change 91-j = x at hx
        omega
      · rintro ⟨j,⟨hj,hsmall⟩,hx⟩
        refine ⟨⟨j,hj,hx⟩,?_⟩
        change 91-j = x at hx
        omega
    have imageCard (U : Finset ℕ) (included : U ⊆ T) :
        (U.image mirror).card = U.card := by
      apply Finset.card_image_of_injOn
      intro i hi j hj eq
      have bi := Finset.mem_Icc.mp (inside (included hi))
      have bj := Finset.mem_Icc.mp (inside (included hj))
      change 91-i = 91-j at eq
      omega
    have left : (W.filter (fun i => i ≤ 45)).card = B := by
      rw [leftImage, imageCard _ (Finset.filter_subset _ _)]
    have right : (W.filter (fun i => ¬ i ≤ 45)).card = A := by
      rw [rightImage, imageCard _ (Finset.filter_subset _ _)]
    exact right ▸ oriented W within legal (left.trans high)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2_H3_R1
