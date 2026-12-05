import W34ArcInverse

/-! # Bounded-denominator rigidity for an occupied arc of an actual integer B3 set -/

namespace W34B3ArcInverse

open W34Signed W34SignedSupport W34OccupiedArc W34ArcInverse

theorem label_mem_signed {D : Finset ℕ} {a : ℕ} (ha : a ∈ D) :
    (a:ℤ) ∈ fullSignedImage D := by
  apply Finset.mem_image.mpr
  refine ⟨((a,a),a),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha,ha⟩,ha⟩,?_⟩
  change (a:ℤ)+a-a=a
  abel

theorem occupied_arc_inverse {D : Finset ℕ} {N : ℕ} (hb : IsB3 D)
    (hN : D ⊆ Finset.Icc 1 N) (hk : 2 ≤ D.card) {θ β δ : ℝ} (hd : 0 ≤ δ)
    (hD : ∀ a ∈ D, inArc θ β δ a) (hsmall : 432*(N:ℝ)*δ < (D.card:ℝ)^3) :
    ∃ q b : ℤ, 0 < q ∧ IsCoprime q b ∧
      (∀ s ∈ D, ∀ t ∈ D, q ∣ (t:ℤ)-s) ∧
      (q:ℝ)*((D.card:ℝ)^3/4-1) ≤ 3*(N:ℝ) ∧
      ((D.card:ℝ)^3/4-1)*|(q:ℝ)*θ-b| ≤ 6*δ := by
  let T := fullSignedImage D
  have hcard : D.card^3 ≤ 4*T.card := signed_card_quarter hb
  have hbig : 2 ≤ T.card := by
    have h := Nat.pow_le_pow_left hk 3
    omega
  have hcard' : (D.card:ℝ)^3 ≤ 4*(T.card:ℝ) := by exact_mod_cast hcard
  have hbox := fullSignedImage_subset_interval hN
  have hmany : 12*((((2*(N:ℤ)-1):ℤ):ℝ)-((2-(N:ℤ):ℤ):ℝ))*(3*δ) < (T.card:ℝ) := by
    push_cast
    linarith only [hcard',hsmall,hd]
  obtain ⟨q,b,hq,hc,hcon,hsize,he⟩ := dense_integer_arc hbig hbox (by linarith : 0 ≤ 3*δ)
    (fun t ht => signed_arc hD ht) hmany
  have hsize' : (q:ℝ)*((T.card:ℝ)-1) ≤ (2*(N:ℝ)-1)-(2-N) := by exact_mod_cast hsize
  have hq' : (0:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq.le
  have hle : (D.card:ℝ)^3/4-1 ≤ (T.card:ℝ)-1 := by linarith only [hcard']
  refine ⟨q,b,hq,hc,fun _ hs _ ht => hcon _ (label_mem_signed hs) _ (label_mem_signed ht),?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hle hq').trans (by linarith only [hsize'])
  · exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans (by linarith only [he])

end W34B3ArcInverse
