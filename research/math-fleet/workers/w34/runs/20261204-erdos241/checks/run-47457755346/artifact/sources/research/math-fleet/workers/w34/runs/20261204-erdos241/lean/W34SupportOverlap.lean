import W34SignedCorrelation

/-!
# A lower bound for sixth energy from signed-support overlap

A represented value outside the image of a repeated positive pair has two
distinct ordered representations. This bound and the resulting support-overlap
inequality hold for every finite set, with no B3 hypothesis.
-/

open scoped BigOperators

namespace W34SupportOverlap

open W34SignedFiber W34SignedSupport W34SignedCorrelation W34Energy W34Difference

def doubledMinus (A : Finset ℕ) : Finset ℤ :=
  (A ×ˢ A).image (fun p : ℕ × ℕ => (p.1 : ℤ) + p.1 - p.2)

theorem card_doubledMinus_le (A : Finset ℕ) : (doubledMinus A).card ≤ A.card ^ 2 := by
  calc
    _ ≤ (A ×ˢ A).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, pow_two]

theorem card_tripleFiber_two_of_not_doubled {A : Finset ℕ} {x : ℤ}
    (hx : x ∈ fullSignedImage A) (hj : x ∉ doubledMinus A) :
    2 ≤ (tripleFiber A x).card := by
  rcases mem_fullSignedImage_iff.mp hx with ⟨⟨⟨a, b⟩, c⟩, hp⟩
  rcases mem_tripleFiber.mp hp with ⟨ha, hb, hc, hv⟩
  change (a : ℤ) + b - c = x at hv
  have hab : a ≠ b := by
    rintro rfl
    exact hj (Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, hv⟩)
  have hq : ((b, a), c) ∈ tripleFiber A x := by
    refine mem_tripleFiber.mpr ⟨hb, ha, hc, ?_⟩
    change (b : ℤ) + a - c = x
    omega
  apply Finset.one_lt_card.mpr
  refine ⟨_, hp, _, hq, ?_⟩
  intro hpq
  exact hab (congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) hpq)

theorem mem_translateSet_iff_sub {S : Finset ℤ} {x t : ℤ} :
    x ∈ translateSet S t ↔ x - t ∈ S := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
    change y + t = x at hyx
    have hxy : x - t = y := by omega
    rwa [hxy]
  · intro hx
    exact Finset.mem_image.mpr ⟨x - t, hx, show x - t + t = x by omega⟩

theorem sum_mem_flag_le (I J : Finset ℤ) :
    (∑ x ∈ I, if x ∈ J then (1 : ℕ) else 0) ≤ J.card := by
  calc
    _ = (I.filter (fun x => x ∈ J)).card := Finset.sum_boole _ _
    _ ≤ _ := Finset.card_le_card (fun _ hx => (Finset.mem_filter.mp hx).2)

theorem overlap_point_bound {A : Finset ℕ} {t x : ℤ} (hx : x ∈ overlap A t) :
    4 ≤ (tripleFiber A x).card * (tripleFiber A (x - t)).card +
      2 * (if x ∈ doubledMinus A then 1 else 0) +
      2 * (if x ∈ translateSet (doubledMinus A) t then 1 else 0) := by
  rcases mem_overlap.mp hx with ⟨hx₁, hx₂⟩
  have h₁ : 1 ≤ (tripleFiber A x).card := Finset.card_pos.mpr (mem_fullSignedImage_iff.mp hx₁)
  have h₂ : 1 ≤ (tripleFiber A (x - t)).card :=
    Finset.card_pos.mpr (mem_fullSignedImage_iff.mp hx₂)
  by_cases hj : x ∈ doubledMinus A
  · by_cases hk : x ∈ translateSet (doubledMinus A) t
    · simp only [if_pos hj, if_pos hk]
      omega
    · have hk' : x - t ∉ doubledMinus A := fun h => hk (mem_translateSet_iff_sub.mpr h)
      have hm := Nat.mul_le_mul h₁ (card_tripleFiber_two_of_not_doubled hx₂ hk')
      simp only [if_pos hj, if_neg hk]
      omega
  · have hg := card_tripleFiber_two_of_not_doubled hx₁ hj
    by_cases hk : x ∈ translateSet (doubledMinus A) t
    · have hm := Nat.mul_le_mul hg h₂
      simp only [if_neg hj, if_pos hk]
      omega
    · have hk' : x - t ∉ doubledMinus A := fun h => hk (mem_translateSet_iff_sub.mpr h)
      have hm := Nat.mul_le_mul hg (card_tripleFiber_two_of_not_doubled hx₂ hk')
      simp only [if_neg hj, if_neg hk]
      omega

/-- Universal support-overlap bound in subtraction-free natural-number form. -/
theorem four_overlap_le_energy_add (A : Finset ℕ) (t : ℤ) :
    4 * (overlap A t).card ≤ energy6 A t + 4 * A.card ^ 2 := by
  let I := overlap A t
  let J := doubledMinus A
  let K := translateSet J t
  let g : ℤ → ℕ := fun x => (tripleFiber A x).card * (tripleFiber A (x - t)).card
  let u : ℤ → ℕ := fun x => if x ∈ J then 1 else 0
  let v : ℤ → ℕ := fun x => if x ∈ K then 1 else 0
  have hPoint : ∀ x ∈ I, 4 ≤ g x + 2 * u x + 2 * v x :=
    fun _ hx => overlap_point_bound hx
  have hU : (∑ x ∈ I, u x) ≤ A.card ^ 2 :=
    (sum_mem_flag_le I J).trans (card_doubledMinus_le A)
  have hK : K.card ≤ J.card := Finset.card_image_le
  have hV : (∑ x ∈ I, v x) ≤ A.card ^ 2 :=
    ((sum_mem_flag_le I K).trans hK).trans (card_doubledMinus_le A)
  have hE : (∑ x ∈ I, g x) = energy6 A t :=
    (energy6_eq_signed_correlation A t).symm
  calc
    4 * (overlap A t).card = ∑ _x ∈ I, 4 := by simp [I, Nat.mul_comm]
    _ ≤ ∑ x ∈ I, (g x + 2 * u x + 2 * v x) := Finset.sum_le_sum hPoint
    _ = (∑ x ∈ I, g x) + 2 * (∑ x ∈ I, u x) + 2 * (∑ x ∈ I, v x) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by rw [hE]; omega

end W34SupportOverlap
