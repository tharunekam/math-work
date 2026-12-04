module

public import RationalModel
public import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Tactic

/-! A positive integer model for dissociated subsets in any finite real set.
The specialization is additive on the ambient rational vector space and agrees
on the chosen set with distinct positive integers. -/
@[expose] public section
namespace JSP801
open Finset

theorem integral_scale_on {α : Type*} (S : Finset α) (q : α → ℚ) :
    ∃ d : ℕ, 0<d ∧ ∃ m : α → ℤ, ∀ x ∈ S, (m x : ℚ) = (d : ℚ) * q x := by
  classical
  let d := ∏ x ∈ S, (q x).den
  have hd : 0 < d := Finset.prod_pos fun x _ ↦ (q x).den_pos
  have each (x) (hx : x ∈ S) : ∃ z : ℤ, (z : ℚ) = (d : ℚ)*q x := by
    have dvd : (q x).den ∣ d := Finset.dvd_prod_of_mem _ hx
    obtain ⟨k,hk⟩ := dvd
    refine ⟨(k : ℤ)*(q x).num,?_⟩
    rw [hk]
    push_cast
    rw [← Rat.den_mul_eq_num]
    ring
  let m (x) : ℤ := if hx : x ∈ S then (each x hx).choose else 0
  refine ⟨d,hd,m,?_⟩
  intro x hx
  simpa only [m,dif_pos hx] using (each x hx).choose_spec

/-- A rational linear functional agrees with an integer-valued strictly
order-preserving realization on the entire finite configuration and at zero. -/
theorem exists_integer_order_model (A : Finset ℝ) :
    ∃ (m : ℝ → ℤ) (F : ℝ →ₗ[ℚ] ℚ), m 0 = 0 ∧
      StrictMonoOn m ((insert 0 A : Finset ℝ) : Set ℝ) ∧
      ∀ a ∈ insert 0 A, (m a : ℚ) = F a := by
  classical
  obtain ⟨L,hl⟩ := exists_rational_order_model A
  obtain ⟨d,hd,m,hm⟩ := integral_scale_on (insert 0 A) (fun x ↦ L x)
  let F : ℝ →ₗ[ℚ] ℚ := (d : ℚ) • L
  refine ⟨m,F,?_,?_,hm⟩
  · have h := hm 0 (Finset.mem_insert_self 0 A)
    simpa using h
  · intro a ha b hb hlt
    have e := mul_lt_mul_of_pos_left (hl ha hb hlt) (show (0:ℚ)<d by exact_mod_cast hd)
    rw [← hm a ha,← hm b hb] at e
    exact_mod_cast e

/-- Any uniform positive integer threshold for dissociation holds for positive
reals, with the same threshold and the same subset size. -/
theorem positive_real_threshold_of_int (n k : ℕ)
    (h : ∀ S : Finset ℤ, n ≤ S.card → (∀ a ∈ S, 0 < a) →
      ∃ T ⊆ S, T.card = k ∧ AddDissociated (T : Set ℤ))
    {A : Finset ℝ} (size : n ≤ A.card) (positive : ∀ a ∈ A, 0 < a) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  obtain ⟨m,F,mzero,mono,model⟩ := exists_integer_order_model A
  have inj : (A : Set ℝ).InjOn m :=
    mono.injOn.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  have hc : (A.image m).card = A.card := Finset.card_image_of_injOn inj
  have pos : ∀ y ∈ A.image m, 0 < y := by
    rintro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    simpa only [mzero] using mono (Finset.mem_insert_self 0 A)
      (Finset.mem_insert_of_mem ha) (positive a ha)
  obtain ⟨T,ht,ct,dt⟩ := h _ (hc ▸ size) pos
  obtain ⟨B,hB,rfl⟩ := Finset.subset_image_iff.mp ht
  have cardB := Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr hB))
  refine ⟨B,hB,cardB ▸ ct,?_⟩
  intro U hU V hV e
  have u : U ⊆ A := (show U ⊆ B from hU).trans hB
  have v : V ⊆ A := (show V ⊆ B from hV).trans hB
  apply (Finset.image_eq_image_iff_of_injOn inj u v).mp
  apply dt (Finset.coe_subset.mpr (Finset.image_mono m (show U ⊆ B from hU)))
    (Finset.coe_subset.mpr (Finset.image_mono m (show V ⊆ B from hV)))
  change (U.image m).sum id = (V.image m).sum id
  have comm (W : Finset ℝ) (w : W ⊆ A) : (((W.image m).sum id : ℤ) : ℚ) = F (W.sum id) := by
    rw [Finset.sum_image (fun a ha b hb hab ↦ inj (w ha) (w hb) hab),map_sum,Int.cast_sum]
    exact Finset.sum_congr rfl fun i hi ↦ model i (Finset.mem_insert_of_mem (w hi))
  apply Int.cast_injective (α := ℚ)
  rw [comm _ u,comm _ v]
  exact congrArg F e

#print axioms exists_integer_order_model
#print axioms positive_real_threshold_of_int
end JSP801
