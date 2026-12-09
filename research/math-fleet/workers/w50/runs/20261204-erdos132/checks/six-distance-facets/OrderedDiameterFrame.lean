import DiameterFrame
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Finset.Sort

namespace Erdos132.DiameterFrame

open Erdos132.CircleChordProgressions renaming sq → chordNormSq, sq_pos → chordNormSq_pos

/-- Cyclic order on any finite ordered enumeration, starting at an arbitrary site. -/
def cyclic {n : Nat} (i j k : Fin n) : Prop :=
  (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)

noncomputable def slope (z : ℂ) : ℝ := z.im / z.re

def originOrder {α : Type*} (p : α → ℂ) (o a b : α) : Prop :=
  b≠o ∧ (a=o ∨ slope (p a)≤slope (p b))

/-- Place the chosen origin first and sort all other sites by slope; arbitrary
ties away from the strictly supported sites may occur. -/
theorem slope_order {α : Type*} [Fintype α] (p : α → ℂ) (o : α) :
    ∃e : Fin (Fintype.card α) ≃ α, ∀ i j, i<j → originOrder p o (e i) (e j) := by
  classical
  let rest := ((Finset.univ : Finset α).erase o).toList
  let cmp := fun a b : α => decide (slope (p a)≤slope (p b))
  let s := rest.mergeSort cmp
  have trans : ∀ a b c : α, cmp a b → cmp b c → cmp a c := by
    intro a b c ab bc
    exact decide_eq_true (le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  have total : ∀ a b : α, cmp a b || cmp b a := by
    intro a b
    rcases le_total (slope (p a)) (slope (p b)) with h|h <;> simp [cmp,h]
  have sorting : s.Pairwise (fun a b => cmp a b = true) := List.pairwise_mergeSort trans total rest
  have avoids {a : α} (h : a∈s) : a≠o := by
    simpa [s,rest] using h
  have contains (a : α) : a∈o::s := by
    by_cases h : a=o
    · simp [h]
    · simp [s,rest,h]
  have nodup : (o::s).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨fun h => avoids h rfl,?_⟩
    apply (List.mergeSort_perm rest cmp).nodup_iff.mpr
    exact Finset.nodup_toList _
  have sorted : (o::s).Pairwise (originOrder p o) := by
    apply List.pairwise_cons.mpr
    refine ⟨(fun y hy => ⟨avoids hy,Or.inl rfl⟩),?_⟩
    exact sorting.imp_of_mem fun _ hb ab => ⟨avoids hb,Or.inr (of_decide_eq_true ab)⟩
  let enum := List.Nodup.getEquivOfForallMemList (o::s) nodup contains
  have len : (o::s).length=Fintype.card α := by
    simpa only [Fintype.card_fin] using Fintype.card_congr enum
  let cast := finCongr len.symm
  refine ⟨cast.trans enum,?_⟩
  intro i j hij
  exact List.pairwise_iff_getElem.mp sorted (cast i).val (cast j).val
    (cast i).isLt (cast j).isLt hij

def Supported {α : Type*} (p : α → ℂ) (i : α) : Prop :=
  ∃ u, ∀ j, i≠j → 0<dot u (p i-p j)

private theorem strict_rays {α : Type*} {p : α → ℂ} {o i j : α} (zero : p o=0)
    (ax : ∀ k, k≠o → 0<(p k).re) (io : i≠o) (jo : j≠o) (ij : i≠j)
    (hs : slope (p i)≤slope (p j)) (hi : Supported p i) (hj : Supported p j) :
    0 < det (p i) (p j) := by
  obtain ⟨u,hu⟩ := hi
  obtain ⟨v,hv⟩ := hj
  have du : 0<dot u (p i) := by simpa [zero] using hu o io
  have dv : 0<dot v (p j) := by simpa [zero] using hv o jo
  have neq := distinct_rays (ax i io) (ax j jo) ⟨u,du,hu j ij⟩ ⟨v,dv,hv i ij.symm⟩
  apply ray_order (ax i io) (ax j jo)
  apply lt_of_le_of_ne hs
  intro h
  have c := (div_eq_div_iff (ne_of_gt (ax i io)) (ne_of_gt (ax j jo))).mp h
  apply neq
  unfold det
  nlinarith only [c]

private theorem det_rotate (a b c : ℂ) : det (b-a) (c-a) = det (c-b) (a-b) := by
  simp only [det,Complex.sub_re,Complex.sub_im]
  ring

theorem ordered_supported {α : Type*} [Fintype α] (p : α → ℂ) (o : α)
    (zero : p o=0) (ax : ∀ k, k≠o → 0<(p k).re) :
    ∃e : Fin (Fintype.card α) ≃ α, ∀ i j k, cyclic i j k →
      Supported p (e i) → Supported p (e j) → Supported p (e k) →
      0<det (p (e j)-p (e i)) (p (e k)-p (e i)) := by
  obtain ⟨e,order⟩ := slope_order p o
  have increasing (i j k : Fin (Fintype.card α)) (ij : i<j) (jk : j<k)
      (si : Supported p (e i)) (sj : Supported p (e j)) (sk : Supported p (e k)) :
      0<det (p (e j)-p (e i)) (p (e k)-p (e i)) := by
    obtain ⟨jo,rest⟩ := order i j ij
    obtain ⟨ko,hjk⟩ := order j k jk
    have v := strict_rays zero ax jo ko (e.injective.ne (ne_of_lt jk))
      (hjk.resolve_left jo) sj sk
    rcases rest with root|hij
    · simpa [root,zero] using v
    · by_cases io : e i=o
      · simpa [io,zero] using v
      · have u := strict_rays zero ax io jo (e.injective.ne (ne_of_lt ij)) hij si sj
        obtain ⟨s,hs⟩ := sj
        have at0 : 0<dot s (p (e j)) := by simpa [zero] using hs o jo
        exact ordered_triple u v at0 (hs _ (e.injective.ne (ne_of_gt ij)))
          (hs _ (e.injective.ne (ne_of_lt jk)))
  refine ⟨e,?_⟩
  intro i j k cyc si sj sk
  rcases cyc with ⟨ij,jk⟩|⟨jk,ki⟩|⟨ki,ij⟩
  · exact increasing i j k ij jk si sj sk
  · rw [det_rotate]
    exact increasing j k i jk ki sj sk si
  · rw [←det_rotate (p (e k)) (p (e i)) (p (e j))]
    exact increasing k i j ki ij sk si sj

def Endpoint {α : Type*} (p : α → ℂ) (D : ℝ) (i : α) : Prop :=
  ∃j, chordNormSq (p i-p j)=D

/-- Every finite plane set with a selected nonzero diameter has a cyclic ordering
of all its sites in which triples of diameter endpoints are strictly positive. -/
theorem ordered_diameter {α : Type*} [Fintype α] (p : α → ℂ) (inj : Function.Injective p)
    (a b : α) (different : a≠b) (bound : ∀ i j, chordNormSq (p i-p j)≤chordNormSq (p b-p a)) :
    ∃e : Fin (Fintype.card α) ≃ α, ∀ i j k, cyclic i j k →
      Endpoint p (chordNormSq (p b-p a)) (e i) → Endpoint p (chordNormSq (p b-p a)) (e j) →
      Endpoint p (chordNormSq (p b-p a)) (e k) →
      0<det (p (e j)-p (e i)) (p (e k)-p (e i)) := by
  let base := p b-p a
  let z := fun i => coordinates (p a) base (p i)
  have positive : 0<chordNormSq base := chordNormSq_pos (sub_ne_zero.mpr (inj.ne different.symm))
  have zinj : Function.Injective z := by
    intro i j same
    by_contra ne
    have h := mul_pos positive (chordNormSq_pos (sub_ne_zero.mpr (inj.ne ne)))
    have eq := coordinates_sq (p a) base (p i) (p j)
    change chordNormSq (z i-z j)=_ at eq
    rw [same,sub_self] at eq
    have zero : chordNormSq 0=0 := by simp [chordNormSq]
    linarith only [eq,zero,h]
  have supported (i : α) (endp : Endpoint p (chordNormSq base) i) : Supported z i := by
    obtain ⟨j,eq⟩ := endp
    refine ⟨z i-z j,?_⟩
    intro k ne
    apply strictly_supported (zinj.ne ne)
    change chordNormSq (coordinates (p a) base (p k)-coordinates (p a) base (p j))≤
      chordNormSq (coordinates (p a) base (p i)-coordinates (p a) base (p j))
    rw [coordinates_sq,coordinates_sq,eq]
    exact mul_le_mul_of_nonneg_left (bound k j) positive.le
  obtain ⟨e,orient⟩ := ordered_supported z a (coordinates_origin (p a) base)
    (fun k ne => horizontal_pos (inj.ne ne) (bound k b))
  refine ⟨e,?_⟩
  intro i j k cyc hi hj hk
  have sign := orient i j k cyc (supported _ hi) (supported _ hj) (supported _ hk)
  change 0<det (coordinates (p a) base (p (e j))-coordinates (p a) base (p (e i)))
    (coordinates (p a) base (p (e k))-coordinates (p a) base (p (e i))) at sign
  rw [coordinates_det] at sign
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos positive.le bad)) sign

end Erdos132.DiameterFrame
#print axioms Erdos132.DiameterFrame.slope_order
#print axioms Erdos132.DiameterFrame.ordered_supported
#print axioms Erdos132.DiameterFrame.ordered_diameter
