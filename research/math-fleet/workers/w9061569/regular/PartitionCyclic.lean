import Mathlib

namespace Erdos552

theorem partition_cyclic_cancel
    (b₁ b₂ b₃ a₁₂ a₂₁ a₂₃ a₃₂ a₃₁ a₁₃ c₁₂ c₂₁ c₂₃ c₃₂ c₃₁ c₁₃ : ℝ)
    (ha₁₂ : a₁₂ = a₂₁) (ha₂₃ : a₂₃ = a₃₂) (ha₃₁ : a₃₁ = a₁₃)
    (hc₁₂ : c₁₂ = c₂₁) (hc₂₃ : c₂₃ = c₃₂) (hc₃₁ : c₃₁ = c₁₃) :
    (b₁-a₁₂+2*c₁₂)-(b₁-a₁₃+2*c₁₃) +
      (b₂-a₂₃+2*c₂₃)-(b₂-a₂₁+2*c₂₁) +
      (b₃-a₃₁+2*c₃₁)-(b₃-a₃₂+2*c₃₂)=0 := by linarith

theorem partition_centered_dual {ι : Type*} (s : Finset ι)
    (e c m : ι → ℝ) (t : ℝ)
    (hc : (∑ i ∈ s, e i*c i) = ∑ i ∈ s, (c i)^2)
    (hm : (∑ i ∈ s, c i*m i) = 0) :
    (∑ i ∈ s, (c i)^2) + 2*t*(∑ i ∈ s, e i*m i)
      - t^2*(∑ i ∈ s, (m i)^2) ≤ ∑ i ∈ s, (e i)^2 := by
  have hp : 0 ≤ ∑ i ∈ s, (e i-c i-t*m i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have heq : (∑ i ∈ s, (e i-c i-t*m i)^2) =
      (∑ i ∈ s, (e i)^2) + (∑ i ∈ s, (c i)^2) + t^2*(∑ i ∈ s, (m i)^2)
        - 2*(∑ i ∈ s, e i*c i) - (2*t)*(∑ i ∈ s, e i*m i) +
        (2*t)*(∑ i ∈ s, c i*m i) := by
    calc
      _ = ∑ i ∈ s, ((e i)^2+(c i)^2+t^2*(m i)^2-2*(e i*c i)
          -(2*t)*(e i*m i)+(2*t)*(c i*m i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hc,hm] at heq
  nlinarith only [hp,heq]

theorem partition_centered_quotient {ι : Type*} (s : Finset ι)
    (e c m : ι → ℝ)
    (hc : (∑ i ∈ s, e i*c i) = ∑ i ∈ s, (c i)^2)
    (hm : (∑ i ∈ s, c i*m i) = 0)
    (hv : 0 < ∑ i ∈ s, (m i)^2) :
    (∑ i ∈ s, (c i)^2) + (∑ i ∈ s, e i*m i)^2/(∑ i ∈ s, (m i)^2)
      ≤ ∑ i ∈ s, (e i)^2 := by
  let D : ℝ := ∑ i ∈ s, e i*m i
  let V : ℝ := ∑ i ∈ s, (m i)^2
  have hV : 0 < V := hv
  have hh := partition_centered_dual s e c m (D/V) hc hm
  change (∑ i ∈ s, (c i)^2)+2*(D/V)*D-(D/V)^2*V ≤ ∑ i ∈ s, (e i)^2 at hh
  change (∑ i ∈ s, (c i)^2)+D^2/V ≤ ∑ i ∈ s, (e i)^2
  have he : 2*(D/V)*D-(D/V)^2*V=D^2/V := by
    field_simp [ne_of_gt hV] <;> ring
  linarith only [hh,he]

theorem partition_binary_contrast_norm (a b c N : ℝ)
    (hN : N = a+b+c) (hp : 0 < N) :
    2*N-((a-b)^2+(b-c)^2+(c-a)^2)/N=6*(a*b+b*c+c*a)/N := by
  field_simp [ne_of_gt hp]
  rw [hN]
  ring

theorem partition_cyclic_strict_separation :
    (3 : ℝ)^2/12=3/4 ∧ (145/4 : ℝ)-(3/4)/6=289/8 ∧
    (289/8 : ℝ)<145/4 := by norm_num

end Erdos552

#print axioms Erdos552.partition_cyclic_cancel
#print axioms Erdos552.partition_centered_dual
#print axioms Erdos552.partition_centered_quotient
#print axioms Erdos552.partition_binary_contrast_norm
#print axioms Erdos552.partition_cyclic_strict_separation
