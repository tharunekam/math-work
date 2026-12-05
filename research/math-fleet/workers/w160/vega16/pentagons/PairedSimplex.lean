import Interpolation
import PairedRounding

/-! Interpolation of two complementary halves with an affine energy bound. -/
namespace W160Pentagon

open scoped BigOperators
open W160Interpolation W160VegaRounding

variable {I : Type} [Fintype I]

private theorem expand_mix (a : I → ℝ) (f : I → V → ℝ) :
    edge adj (mix a f) (mix a f) =
      ∑ i, ∑ j, a i*a j*edge adj (f i) (f j) := by
  rw [edge_mix_left]
  simp_rw [edge_mix_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem weighted_mean (a b : I → ℝ) (hn : (∑ i, a i) = 1) :
    (∑ i, ∑ j, a i*a j*((b i+b j)/2)) = ∑ i, a i*b i := by
  have hterm (i j : I) :
      a i*a j*((b i+b j)/2) = (a i*b i/2)*a j + a i*(a j*b j/2) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hn, mul_one]
  rw [← Finset.sum_mul,hn,one_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem paired_simplex (l r : I → V → ℝ) (b a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hn : (∑ i, a i) = 1)
    (hl : ∀ i x, 0 ≤ l i x) (hr : ∀ i x, 0 ≤ r i x)
    (hm : ∀ i, (∑ x, l i x) = 1/2)
    (hcross : ∀ i j, edge adj (l i) (l j) + edge adj (r i) (r j) ≤ (b i+b j)/2) :
    let w := mix a (fun i x => l i x+r i x)
    ∃ (S : Finset V) (j : V), j ∉ S ∧ (∑ x ∈ S, w x) ≤ 1/2 ∧
      1/2 - (∑ x ∈ S, w x) ≤ w j ∧
      energy (choose w S j) + energy (fun x => w x - choose w S j x) ≤ ∑ i, a i*b i := by
  let w := mix a (fun i x => l i x + r i x)
  let s := mix a l
  have hsum (x : V) : w x = s x + mix a r x := by
    simp only [w,s,mix,mul_add,Finset.sum_add_distrib]
  have hs (x : V) : 0 ≤ s x ∧ s x ≤ w x := by
    have h1 : 0 ≤ s x := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hl i x)
    have h2 : 0 ≤ mix a r x := Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hr i x)
    exact ⟨h1,by rw [hsum]; linarith⟩
  have hmass : (∑ x, s x) = 1/2 := by
    change (∑ x, mix a l x) = 1/2
    rw [mix_sum]
    simp_rw [hm]
    rw [← Finset.sum_mul,hn,one_mul]
  have hrest : (fun x => w x - s x) = mix a r := by funext x; rw [hsum]; ring
  have he : energy s + energy (fun x => w x-s x) ≤ ∑ i, a i*b i := by
    rw [hrest]
    change edge adj (mix a l) (mix a l) + edge adj (mix a r) (mix a r) ≤ _
    rw [expand_mix,expand_mix,← Finset.sum_add_distrib,← weighted_mean a b hn]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hcross i j) (mul_nonneg (ha i) (ha j))
  obtain ⟨S,j,hj,hS,hcap,hq⟩ := W160PairedRounding.paired_half_to_mask G w s hs hmass
  change energy (choose w S j) + energy (fun x => w x-choose w S j x) ≤
    energy s + energy (fun x => w x-s x) at hq
  exact ⟨S,j,hj,hS,hcap,hq.trans he⟩

end W160Pentagon
