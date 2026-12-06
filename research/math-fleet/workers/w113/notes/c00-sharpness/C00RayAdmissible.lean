import H1Bridge
import FullIndependenceNumber
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
open W113Vega13

namespace VegaPhysicalRay

def cycle : Finset Vertex := {p 0, t 0, t 1, t 2, t 3}
def cN (z : Vertex) : ℕ := if z ∈ cycle then 1 else 0
def unitN (_ : Vertex) : ℕ := 1
noncomputable def ray (e : ℝ) (z : Vertex) : ℝ := ((1-e)/5) * (cN z : ℝ) + e/13

private theorem card_le_five (I : Finset Vertex)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) : I.card ≤ 5 := by
  have eq (x y : Vertex) : VegaColumns.registeredAdj 2 x y ↔ Adj x y := by
    cases x <;> cases y <;> rfl
  have ind' : VegaColumns.fullIndependent (d := 2) I.toLeft.toList I.toRight.toList := by
    intro x hx y hy
    have mem (z : Vertex) (hz : VegaColumns.inFamily (d := 2) I.toLeft.toList I.toRight.toList z) : z∈I := by
      cases z with
      | inl a => simpa [VegaColumns.inFamily] using hz
      | inr a => simpa [VegaColumns.inFamily] using hz
    exact fun h => ind x (mem x hx) y (mem y hy) ((eq x y).mp h)
  have h := VegaColumns.full_independent_cardinality (d := 2) (by decide)
    I.toLeft.toList I.toRight.toList I.toLeft.nodup_toList I.toRight.nodup_toList ind'
  simpa only [Finset.length_toList, Finset.card_toLeft_add_card_toRight] using h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem cycle_small : ∀ J ∈ cycle.powerset,
    (∀ x ∈ J, ∀ y ∈ J, ¬ Adj x y) → J.card ≤ 2 := by decide +kernel

private theorem cycle_count (I : Finset Vertex)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) : (∑ z ∈ I, cN z) ≤ 2 := by
  let J := I.filter (fun z => z∈cycle)
  have sub : J⊆cycle := fun _ hz => (Finset.mem_filter.mp hz).2
  have h := cycle_small J (Finset.mem_powerset.mpr sub)
    (fun x hx y hy => ind x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
  have count : (∑ z ∈ I, cN z) = J.card := by
    simp only [cN, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.cast_id, mul_one, J]
  exact count.trans_le h

def edgeCount (f g : Vertex → ℕ) : ℕ :=
  ∑ x, ∑ y, if Adj x y then f x * g y else 0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem counts :
    edgeCount cN cN = 10 ∧ edgeCount cN unitN = 23 ∧
    edgeCount unitN cN = 23 ∧ edgeCount unitN unitN = 56 := by decide +kernel

private theorem eval_edges (a b : ℝ) :
    (∑ x, ∑ y, if Adj x y then (a*(cN x : ℝ)+b)*(a*(cN y : ℝ)+b) else 0) =
    a*a*10 + a*b*23 + b*a*23 + b*b*56 := by
  obtain ⟨h1,h2,h3,h4⟩ := counts
  calc
    _ = a*a*(edgeCount cN cN : ℝ) + a*b*(edgeCount cN unitN : ℝ) +
        b*a*(edgeCount unitN cN : ℝ) + b*b*(edgeCount unitN unitN : ℝ) := by
      simp only [edgeCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul,
        unitN, Nat.cast_one, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : Adj x y <;> simp [h] <;> ring
    _ = _ := by rw [h1,h2,h3,h4]; norm_num

theorem full_energy (e : ℝ) :
    (∑ x, ∑ y, if Adj x y then ray e x * ray e y else 0) =
    (1-e)^2*(2/5) + 2*(1-e)*e*(23/65) + e^2*(56/169) := by
  calc
    _ = ((1-e)/5)*((1-e)/5)*10 + ((1-e)/5)*(e/13)*23 +
        (e/13)*((1-e)/5)*23 + (e/13)*(e/13)*56 := eval_edges ((1-e)/5) (e/13)
    _ = _ := by ring

private theorem sum_ray (e : ℝ) (I : Finset Vertex) :
    (∑ z ∈ I, ray e z) = ((1-e)/5) * (∑ z ∈ I, cN z : ℕ) + (I.card:ℝ)*(e/13) := by
  simp [ray, Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul]

private theorem total_cN : (∑ z, cN z) = 5 := by decide +kernel
private theorem total_card : (Finset.univ : Finset Vertex).card = 13 := by decide +kernel
private theorem pentagon_cN : (∑ i : Fin 5, cN (p i)) = 1 := by decide +kernel
private theorem pair_cN : ∀ i : Fin 5, (∑ z ∈ crownI (cellTemplate i), cN z) ≤ 1 ∧
    (crownI (cellTemplate i)).card = 2 := by decide +kernel

private theorem ray_positive (e : ℝ) (he : 0<e) (he1 : e≤1) (z : Vertex) : 0<ray e z := by
  unfold ray
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)

theorem pairs_strict (e : ℝ) (he : 0<e) (he1 : e≤1) (i : Fin 5) :
    pairMass (ray e) i < 11/50 := by
  obtain ⟨hcount,hcard⟩ := pair_cN i
  have hc : ((∑ z ∈ crownI (cellTemplate i), cN z : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcount
  rw [pairMass, sum_ray, hcard]
  have one : 0 ≤ (1-e)/5 := by linarith
  calc
    _ ≤ ((1-e)/5)*1 + ((2 : ℕ) : ℝ)*(e/13) :=
      add_le_add (mul_le_mul_of_nonneg_left hc one) (le_refl _)
    _ < 11/50 := by norm_num <;> linarith

theorem admissible (e : ℝ) (he : 0<e) (he1 : e≤1) : Admissible (ray e) := by
  refine ⟨fun z => (ray_positive e he he1 z).le, ?_, ray_positive e he he1 _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_ray, total_cN, total_card]
    push_cast
    ring
  · have h : cN (t 1) = cN (t 0) := by decide
    simp only [ray,h,le_refl]
  · have h : cN (t 3) = cN (t 0) := by decide
    simp only [ray,h,le_refl]
  · have l : cN (t 4) = 0 := by decide
    have r : cN (t 3) = 1 := by decide
    simp only [ray,l,r,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,zero_add]
    linarith
  · simp only [ray,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin,← Nat.cast_sum,pentagon_cN]
    norm_num
    linarith
  · rw [full_energy]
    have h : 0≤e*(1-e) := mul_nonneg he.le (sub_nonneg.mpr he1)
    nlinarith [sq_nonneg (1-e),sq_nonneg e]
  · intro I hind
    have hc : ((∑ z ∈ I, cN z : ℕ) : ℝ) ≤ 2 := by exact_mod_cast cycle_count I hind
    have hu : (I.card:ℝ) ≤ 5 := by exact_mod_cast card_le_five I hind
    rw [sum_ray]
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hc),
      mul_nonneg he.le (sub_nonneg.mpr hu)]

theorem complete_admission (e : ℝ) (he : 0<e) (he1 : e≤1) :
    Admissible (ray e) ∧ InStrongCell (OuterForms.bits 0) (ray e) ∧
    (∀ z, 0<ray e z) ∧ ∀ i, pairMass (ray e) i < 11/50 := by
  refine ⟨admissible e he he1, ?_, ray_positive e he he1, pairs_strict e he he1⟩
  intro i
  have low : OuterForms.bits 0 i = false := by simp [OuterForms.bits]
  simpa only [low, Bool.false_eq_true, if_false] using (pairs_strict e he he1 i).le

end VegaPhysicalRay
#print axioms VegaPhysicalRay.full_energy
#print axioms VegaPhysicalRay.complete_admission
