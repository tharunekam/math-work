import TopLayers
import Exterior
import GlobalIteration
import TopOrder

namespace MO121687.Full
open Finset MvPolynomial
open MO121687.TopHinge (fourMass slots misses localGap)
open MO121687.TopOrder (UpperMass weighted_sum_nonneg)

noncomputable def component {σ : Type*} (q s b : ℕ) (xs : List (Poly σ)) : Poly σ :=
  xs.prod^q*elem (xs.map (·^2)) s*elem xs b

def region (s b : ℕ) := range (s+1) ×ˢ range (b+1)

noncomputable def rawExt {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ) :=
  pre.prod^q*elem (pre.map (·^2)) (s-i.1)*elem pre (b-i.2)

/-- Partition the two global elementary sums by their numbers of selected
top labels. This is the exact fixed-size conditioning step. -/
theorem component_split {σ : Type*} (pre : List (Poly σ)) (a t : Poly σ)
    (h q s b : ℕ) :
    component q s b (pre++a::List.replicate h t) =
      ∑ i ∈ region s b, rawExt pre q s b i * selectedTop a t h q i.1 i.2 := by
  unfold component
  rw [List.map_append,elem_append,elem_append,List.prod_append,List.prod_cons,List.prod_replicate,mul_pow]
  rw [region,sum_product]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm (s:=range (b+1))]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold rawExt selectedTop
  simp only [topElem,List.map_cons,List.map_replicate,pow_one]
  ring

def layerWeight (k g s u : ℕ) : ℚ := (g.choose u:ℚ)*(k.choose (s-u):ℚ)
def gridWeight (k g s b : ℕ) (i : ℕ×ℕ) := layerWeight k g s i.1 * layerWeight k g b i.2

theorem exterior_weight {σ : Type*} (pre : List (Poly σ)) (q g s b : ℕ) (i : ℕ×ℕ) :
    rawExt pre q s b i * (g.choose i.1:Poly σ)*(g.choose i.2:Poly σ) =
      C (gridWeight pre.length g s b i)*exterior pre q s b i := by
  have h₁ := recover_elem (pre.map (·^2)) (s-i.1)
  have h₂ := recover_elem pre (b-i.2)
  simp only [List.length_map] at h₁
  unfold rawExt gridWeight layerWeight exterior
  simp only [map_mul,map_natCast]
  rw [←h₁,←h₂]
  ring

private theorem gain_beyond {g q u v d L : ℕ} (h : L < d) :
    localGap g L d q u v = 0 := by
  unfold localGap TopHinge.gain
  rw [Nat.choose_eq_zero_of_lt h]
  simp only [Nat.cast_zero,zero_mul,zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro j _
  simp [Nat.choose_eq_zero_of_lt (show L-slots q j < d by omega)]

private theorem weight_outside {k g s b : ℕ} {i : ℕ×ℕ} (hi : i ∈ region s b)
    (hn : i ∉ grid k g s b) : gridWeight k g s b i = 0 := by
  have h := mem_product.mp hi
  have hu := mem_range_succ_iff.mp h.1
  have hv := mem_range_succ_iff.mp h.2
  rw [mem_grid] at hn
  by_cases hgu : i.1 ≤ g
  · by_cases hku : s-i.1 ≤ k
    · by_cases hgv : i.2 ≤ g
      · have hkv : k < b-i.2 := by omega
        simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt hkv]
      · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgv)]
    · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hku)]
  · simp [gridWeight,layerWeight,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgu)]

/-- The condition used by the finite upper-set certificates and the
unrestricted analytic ranges. The weights are unnormalized counts. -/
def ComponentCertificate (k g q s b : ℕ) : Prop :=
  ∀ d ≤ q*g+2*s+b, UpperMass (grid k g s b) (fun i =>
    gridWeight k g s b i * localGap g (totalSlots q g i.1 i.2) d q i.1 i.2)

theorem component_gain_identity {σ : Type*} (pre : List (Poly σ)) (a z : Poly σ)
    (h q s b : ℕ) :
    let g := h+1
    let t := a+C (misses g)*z
    component q s b (pre++List.replicate g t) - component q s b (pre++a::List.replicate h (a+z)) =
      ∑ d ∈ range (q*g+2*s+b+1),
      (∑ i ∈ grid pre.length g s b,
        C (gridWeight pre.length g s b i * localGap g (totalSlots q g i.1 i.2) d q i.1 i.2) *
        exteriorTest pre a q g s b d i)*z^d := by
  let g := h+1
  let D := q*g+2*s+b
  let t := a+C (misses g)*z
  let R := region s b
  let W := gridWeight pre.length g s b
  let E := exterior pre q s b
  let L := fun i : ℕ×ℕ => totalSlots q g i.1 i.2
  let prob := fun i : ℕ×ℕ => fourMass g i.1 i.2
  have hL i (hi : i ∈ R) : L i ≤ D := by
    have h := mem_product.mp hi
    have hu := mem_range_succ_iff.mp h.1
    have hv := mem_range_succ_iff.mp h.2
    dsimp [L,D,totalSlots]; omega
  have hcond i (_hi : i ∈ R) j (_hj : j ∈ (univ : Finset (Bool×Bool))) :
      slots q j ≤ L i ∨ prob i j=0 := TopHinge.slots_le_or_zero _ _ _ _ (by dsimp [g]; omega) _
  have hex := grouped_gain_identity R univ W E (fun _ => slots q) prob a z (misses g) L D hL hcond
  have hrow (i : ℕ×ℕ) :
      rawExt pre q s b i*selectedTop t t h q i.1 i.2 -
      rawExt pre q s b i*selectedTop a (a+z) h q i.1 i.2 =
      C (W i)*E i*(t^(L i) -
        ∑ j, C (prob i j)*a^(slots q j)*(a+z)^(L i-slots q j)) := by
    rw [selectedTop_diag,selectedTop_old,←mul_sub,←mul_sub]
    rw [←exterior_weight pre q g s b i]
    dsimp [g,L]
    ring
  change component q s b (pre++List.replicate (h+1) t) - _ = _
  rw [List.replicate_succ,component_split,component_split,←sum_sub_distrib]
  rw [sum_congr rfl (fun i _ => hrow i),hex]
  apply sum_congr rfl
  intro d _
  congr 1
  change (∑ i ∈ R, C (W i * localGap g (L i) d q i.1 i.2)*(E i*a^(L i-d))) = _
  symm
  apply sum_subset_zero_on_sdiff
  · intro i hi
    obtain ⟨⟨hu,_,_⟩,⟨hv,_,_⟩⟩ := mem_grid.mp hi
    exact mem_product.mpr ⟨mem_range_succ_iff.mpr hu,mem_range_succ_iff.mpr hv⟩
  · intro i hi
    have hz : W i = 0 := weight_outside (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
    rw [hz,zero_mul,map_zero,zero_mul]
  · intro i _
    change C (W i*localGap g (L i) d q i.1 i.2)*exteriorTest pre a q g s b d i =
      C (W i*localGap g (L i) d q i.1 i.2)*(E i*a^(L i-d))
    by_cases hd : d ≤ L i
    · rw [show exteriorTest pre a q g s b d i = E i*a^(L i-d) from if_pos hd]
    · have hz := gain_beyond (g:=g) (q:=q) (u:=i.1) (v:=i.2) (Nat.lt_of_not_ge hd)
      rw [hz,mul_zero,map_zero,zero_mul,zero_mul]

theorem component_merge {σ : Type*} (pre : List (Poly σ)) (a z : Poly σ)
    (h q s b : ℕ) (hp : ∀ x ∈ pre, Positive x) (hb : ∀ x ∈ pre, Below x a)
    (ha : Positive a) (hz : Positive z) (cert : ComponentCertificate pre.length (h+1) q s b) :
    Below (component q s b (pre++a::List.replicate h (a+z)))
      (component q s b (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z))) := by
  rw [below_iff,←miss_ratio,component_gain_identity]
  apply Positive.sum
  intro d hd
  apply Positive.mul _ (hz.pow d)
  intro m
  rw [coeff_sum]
  simp only [coeff_C_mul]
  have H := weighted_sum_nonneg (cert d (mem_range_succ_iff.mp hd))
    (fun i _ => exteriorTest_positive pre a q (h+1) s b d i hp ha m)
    (exteriorTest_mono pre a q (h+1) s b d hp ha hb m)
  simpa only [mul_comm] using H

#print axioms component_merge
end MO121687.Full
