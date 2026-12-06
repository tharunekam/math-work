import InertProgression
import IntrinsicPolynomialHeight
import QuadraticPrimeSample

namespace Erdos132.IntrinsicPrimeSample

open Finset
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (rareDistances)

private theorem scaled_frame (A : Finset Plane) (c H : ℕ) (hc : 0 < c) (two : 2 ≤ A.card)
    (f : Plane → RationalNormFrame.Point) (t : ℚ) (label : ℝ → ℤ)
    (metric : ∀ x ∈ A, ∀ y ∈ A, (label (dist x y) : ℚ) = t*RationalNormFrame.norm c (f x) (f y))
    (height : ∀ d ∈ rareDistances A, 0 < label d ∧ label d ≤ (H : ℤ)) :
    ∃ (site : Plane → QuadraticLatticeHeight.Site) (tag : ℝ → ℤ),
      (∀ x ∈ A, ∀ y ∈ A, tag (dist x y) = QuadraticLatticeHeight.normSq c (site x) (site y)) ∧
      ∀ d ∈ rareDistances A, 0 < tag d ∧ tag d ≤ ((4*c*H^2 : ℕ) : ℤ) := by
  obtain ⟨a, ha, b, hb, rare⟩ := RationalQuadraticHeight.rare_anchor A (by omega)
  obtain ⟨site, frame⟩ := RationalNormFrame.integral_frame (A : Set Plane) a b ha hb c t f
    (fun x y => label (dist x y)) metric
  let factor : ℤ := 4*(c : ℤ)*label (dist a b)
  have positive : 0 < factor := by
    dsimp [factor]
    exact mul_pos (by positivity) (height _ rare).1
  refine ⟨site, fun d => factor*label d, ?_, ?_⟩
  · intro x hx y hy
    exact (frame x hx y hy).symm
  · intro d hd
    refine ⟨mul_pos positive (height d hd).1, ?_⟩
    have anchor : factor ≤ 4*(c : ℤ)*(H : ℤ) :=
      mul_le_mul_of_nonneg_left (height _ rare).2 (by positivity)
    have bound := mul_le_mul anchor (height d hd).2 (height d hd).1.le (by positivity)
    calc
      factor*label d ≤ (4*(c : ℤ)*(H : ℤ))*(H : ℤ) := bound
      _ = ((4*c*H^2 : ℕ) : ℤ) := by push_cast; ring

/-- Quantitative obstruction in terms of the actual normalized rare height H.
The rational coordinate denominator of a site never enters the inequality. -/
theorem product (A : Finset Plane) (c H : ℕ) (hc : 0 < c) (two : 2 ≤ A.card)
    (model : IntrinsicPolynomialHeight.ModelAtHeight A c H)
    (P : Finset ℕ) (eligible : ∀ p ∈ P, p.Prime ∧ p%4=3 ∧ ∃ r : ℤ,
      (p:ℤ) ∣ r^2-(c:ℤ) ∧ ¬ (p:ℤ) ∣ r) (small : ∀ p ∈ P, p^2 < A.card) :
    A.card^P.card ≤ (4*c*H^2)^(2*(rareDistances A).card) := by
  obtain ⟨f, t, label, metric, height⟩ := IntrinsicPolynomialHeight.rational_model_at_height A c H hc model
  obtain ⟨site, tag, representation, bounded⟩ := scaled_frame A c H hc two f t label metric height
  exact QuadraticPrimeSample.product c A site tag representation (4*c*H^2) bounded P eligible two small

/-- An explicit test for any requested number of rare distances, allowing
both the square class and the normalized height to depend on the configuration. -/
theorem at_least (A : Finset Plane) (c H m : ℕ) (hc : 0 < c) (two : 2 ≤ A.card)
    (model : IntrinsicPolynomialHeight.ModelAtHeight A c H)
    (P : Finset ℕ) (eligible : ∀ p ∈ P, p.Prime ∧ p%4=3 ∧ ∃ r : ℤ,
      (p:ℤ) ∣ r^2-(c:ℤ) ∧ ¬ (p:ℤ) ∣ r) (small : ∀ p ∈ P, p^2 < A.card)
    (positive : 0 < H) (enough : (4*c*H^2)^(2*(m-1)) < A.card^P.card) :
    m ≤ (rareDistances A).card := by
  have h := product A c H hc two model P eligible small
  by_contra! few
  have expBound : 2*(rareDistances A).card ≤ 2*(m-1) := by omega
  have upper := Nat.pow_le_pow_right (by positivity : 0 < 4*c*H^2) expBound
  exact (not_lt_of_ge (h.trans upper)) enough

/-- The quantitative estimate for the single reduced residue class −1 (mod 4c).
The root witnesses are provided by quadratic reciprocity uniformly in p. -/
theorem progression_product (A : Finset Plane) (c H : ℕ) (hc : 0 < c) (two : 2 ≤ A.card)
    (model : IntrinsicPolynomialHeight.ModelAtHeight A c H) (P : Finset ℕ)
    (primes : ∀ p ∈ P, p.Prime ∧ p % (4*c) = 4*c-1) (small : ∀ p ∈ P, p^2 < A.card) :
    A.card^P.card ≤ (4*c*H^2)^(2*(rareDistances A).card) :=
  product A c H hc two model P
    (fun p hp => InertProgression.eligible c p hc (primes p hp).1 (primes p hp).2) small

end Erdos132.IntrinsicPrimeSample
#print axioms Erdos132.IntrinsicPrimeSample.product
#print axioms Erdos132.IntrinsicPrimeSample.at_least

#print axioms Erdos132.IntrinsicPrimeSample.progression_product
