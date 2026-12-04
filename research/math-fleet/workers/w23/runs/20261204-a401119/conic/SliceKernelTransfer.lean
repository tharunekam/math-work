import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceLinearKernel [Fintype K] [DecidableEq K] (T : K) : Finset K :=
  Finset.univ.filter (fun h => normEightLinear T h=0)

noncomputable def sliceEightParameters (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun T => (sliceLinearKernel T).card=8)

theorem slice_kernel_factor (T h : K) : normEightLinear T h=
    (h^2+h)*((T+1)*normEightCubic (h^2+h)+1) := by
  calc
    _=(T+1)*(h^8+h)+(h^2+h) := by
      unfold normEightLinear
      linear_combination -CharTwo.add_self_eq_zero h
    _=_ := by rw [←norm_eight_pair_cubic]; ring

theorem slice_as_fiber_card [Fintype K] [DecidableEq K] (u : K) (hu : ∃ y : K, y^2+y=u) :
    (Finset.univ.filter (fun h : K => h^2+h=u)).card=2 := by
  classical
  obtain ⟨y,hy⟩ := hu
  have hn : y≠y+1 := fun e => zero_ne_one (add_left_cancel ((add_zero y).trans e))
  have he : Finset.univ.filter (fun h : K => h^2+h=u)={y,y+1} := by
    ext h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rw [←klo_denominator_equal,inv_inj,←hy]
    constructor <;> intro e <;> linear_combination -e
  rw [he]
  simp [hn]

theorem slice_kernel_one [Fintype K] [DecidableEq K] :
    (sliceLinearKernel (1:K)).card=2 := by
  have he : sliceLinearKernel (1:K)=Finset.univ.filter (fun h : K => h^2+h=0) := by
    ext h
    simp only [sliceLinearKernel,Finset.mem_filter,Finset.mem_univ,true_and,normEightLinear,
      CharTwo.add_self_eq_zero,zero_mul,zero_add,one_mul]
  rw [he]
  exact slice_as_fiber_card 0 ⟨0, by simp⟩

theorem slice_kernel_inverse_iff {t s : K} (ht : t≠0) : t*s+1=0 ↔ s=t⁻¹ := by
  rw [CharTwo.add_eq_zero]
  constructor
  · intro e
    calc
      s=(t⁻¹*t)*s := by rw [inv_mul_cancel₀ ht,one_mul]
      _=t⁻¹ := by rw [mul_assoc,e,mul_one]
  · rintro rfl
    exact mul_inv_cancel₀ ht

theorem slice_kernel_iff [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) {T : K} (hT : T≠1) (h : K) :
    h ∈ sliceLinearKernel T ↔ h^2+h ∈ insert 0 (sliceCubicRoots L (T+1)⁻¹) := by
  have ht : T+1≠0 := fun e => hT (CharTwo.add_eq_zero.mp e)
  simp only [sliceLinearKernel,Finset.mem_filter,Finset.mem_univ,true_and,slice_kernel_factor,
    mul_eq_zero,slice_kernel_inverse_iff ht,Finset.mem_insert,slice_cubic_mem]
  have htr := (hL (h^2+h)).mp ⟨h,rfl⟩
  by_cases hz : h^2+h=0 <;> simp [hz,htr]

theorem slice_kernel_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) {T : K} (hT : T≠1) :
    (sliceLinearKernel T).card=2+2*(sliceCubicRoots L (T+1)⁻¹).card := by
  classical
  let Y := insert 0 (sliceCubicRoots L (T+1)⁻¹)
  have hmap : ∀ h ∈ sliceLinearKernel T, h^2+h ∈ Y :=
    fun h hh => (slice_kernel_iff L hL hT h).mp hh
  have hf (u : K) (hu : u ∈ Y) :
      ((sliceLinearKernel T).filter (fun h => h^2+h=u)).card=2 := by
    have he : (sliceLinearKernel T).filter (fun h => h^2+h=u)=
        Finset.univ.filter (fun h : K => h^2+h=u) := by
      ext h
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · exact And.right
      · intro hh
        exact ⟨(slice_kernel_iff L hL hT h).mpr (hh.symm ▸ hu),hh⟩
    have hz : L u=0 := by
      rcases Finset.mem_insert.mp hu with rfl|hh
      · exact map_zero L
      · exact ((slice_cubic_mem L u _).mp hh).2.1
    rw [he]
    exact slice_as_fiber_card u ((hL u).mpr hz)
  have hzero : (0:K) ∉ sliceCubicRoots L (T+1)⁻¹ := by simp [slice_cubic_mem]
  calc
    _=∑ u ∈ Y, ((sliceLinearKernel T).filter (fun h => h^2+h=u)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _=∑ _u ∈ Y, 2 := Finset.sum_congr rfl hf
    _=_ := by simp [Y,hzero]; omega

theorem slice_eight_parameters_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2)
    (hL : ∀ u : K, (∃ y : K, y^2+y=u) ↔ L u=0) :
    (sliceEightParameters K).card=((sliceTriples L).erase 0).card := by
  classical
  let f : K → K := fun c => c⁻¹+1
  have hfi : Function.Injective f := fun a b e => inv_inj.mp (add_right_cancel e)
  have he : sliceEightParameters K=((sliceTriples L).erase 0).image f := by
    ext T
    simp only [sliceEightParameters,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      Finset.mem_erase,sliceTriples]
    constructor
    · intro h
      have hn : T≠1 := by rintro rfl; rw [slice_kernel_one] at h; omega
      have hc : T+1≠0 := fun e => hn (CharTwo.add_eq_zero.mp e)
      have hh := slice_kernel_card L hL hn
      refine ⟨(T+1)⁻¹,⟨inv_ne_zero hc,by omega⟩,?_⟩
      simp only [f,inv_inv,CharTwo.add_cancel_right]
    · rintro ⟨c,⟨hc,h3⟩,rfl⟩
      have hf0 : f c≠1 := by
        intro e
        have hiz : c⁻¹=0 := add_right_cancel (show c⁻¹+1=0+1 by simpa only [zero_add] using e)
        exact hc (inv_eq_zero.mp hiz)
      rw [slice_kernel_card L hL hf0]
      simp only [f,CharTwo.add_cancel_right,inv_inv,h3]
  rw [he,Finset.card_image_of_injective _ hfi]

end MathFleet.W23.A401119
