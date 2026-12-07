import RegisteredFrequencyMargin

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

/-- The weighted additive quadruple sum controls the fourth power of the
whole mass, by Cauchy–Schwarz on cyclic difference multiplicities. -/
theorem cyclic_weighted_quadruple_count {p : ℕ} [NeZero p] (w : ZMod p → ℝ) :
    (∑ x, w x)^4 ≤ (p:ℝ)*∑ d : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
      (w x*w (x+d))*(w y*w (y+d)) := by
  classical
  let C (d : ZMod p) := ∑ x : ZMod p, w x*w (x+d)
  have sumC : (∑ d, C d)=(∑ x, w x)^2 := by
    dsimp only [C]
    rw [sum_comm]
    have shift (x : ZMod p) : (∑ d, w (x+d))=∑ d, w d := by
      exact (Equiv.addLeft x).sum_comp w
    simp only [← mul_sum,shift,← sum_mul,pow_two]
  have squareC (d : ZMod p) : C d^2 =
      ∑ x : ZMod p, ∑ y : ZMod p, (w x*w (x+d))*(w y*w (y+d)) := by
    simp only [C,pow_two,← mul_sum,← sum_mul]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod p => (1:ℝ)) C
  have cs' : (∑ d, C d)^2 ≤ (p:ℝ)*∑ d, C d^2 := by
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card] using cs
  rw [sumC,show ((∑ x, w x)^2)^2=(∑ x, w x)^4 by ring] at cs'
  simpa only [squareC] using cs'

/-- On a common separately Freiman domain the product property has
parameter one: every additive quadruple in the support is respected by
every one of the prescribed sections, however many are tested at once. -/
theorem weighted_common_frequency_product {p n : ℕ} [Fact p.Prime]
    (ξ : (Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)
    (e : Equiv.Perm (Fin (n+1))) (B : Finset (Fin (n+1) → ZMod p))
    (law : FrequencyLines ξ e B) (T : Set (Fin n → ZMod p)) (w : ZMod p → ℝ)
    (support : ∀ h, w h ≠ 0 → ∀ t ∈ T, h ∈ frequencyFiber (frequencyCoordinate e) B t) :
    let value (t : Fin n → ZMod p) (h : ZMod p) :=
      AddChar.zmodAddEquiv.symm (ξ (frequencyCoordinate e (t,h)))
    (∑ h, w h)^4 ≤ (p:ℝ)*∑ d : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
      if ∀ t ∈ T, value t x+value t (y+d)=value t (x+d)+value t y
      then (w x*w (x+d))*(w y*w (y+d)) else 0 := by
  classical
  intro value
  let weight (d x y : ZMod p) := (w x*w (x+d))*(w y*w (y+d))
  have exactWeight (d x y : ZMod p) :
      (if ∀ t ∈ T, value t x+value t (y+d)=value t (x+d)+value t y
       then weight d x y else 0) = weight d x y := by
    by_cases hw : weight d x y=0
    · simp [hw]
    · obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hw
      obtain ⟨hx,hxd⟩ := mul_ne_zero_iff.mp h1
      obtain ⟨hy,hyd⟩ := mul_ne_zero_iff.mp h2
      apply if_pos
      intro t ht
      have hom := (law t).mono (by decide : 2≤6)
      exact hom.add_eq_add (support x hx t ht) (support (y+d) hyd t ht)
        (support (x+d) hxd t ht) (support y hy t ht) (by abel)
  change (∑ h, w h)^4 ≤ (p:ℝ)*∑ d : ZMod p, ∑ x : ZMod p, ∑ y : ZMod p,
      (if ∀ t ∈ T, value t x+value t (y+d)=value t (x+d)+value t y then weight d x y else 0)
  simp only [exactWeight]
  exact cyclic_weighted_quadruple_count w

end E138Regularity.Higher
