import W160Mask
import SupportLift
import TenMeaning

/-! Support homomorphisms into the checked ten-class graph give the mask and pivot
of the registered heavy Vega16 problem. Zero-weight vertices need not preserve edges. -/
namespace W160TenSupport

open W160VegaRounding
open scoped BigOperators

abbrev X := Fin 10

def Target : Prop :=
  ∀ w : X → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ a : X → Bool,
      (∀ i j, a i = true → a j = true → ¬W160TenMeaning.rel i j) →
      (∑ i, if a i then w i else 0) ≤ 2/5) →
    ∃ t : X → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧ (∑ i, t i) = 1/2 ∧
      W160Interpolation.edge W160TenMeaning.rel t t ≤ 1/25

theorem mask_of_support_hom (target : Target) (f : V → X) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hom : ∀ i j, adj i j → 0 < w i → 0 < w j → W160TenMeaning.rel (f i) (f j)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  classical
  have hn' : (∑ j, W160SupportLift.push f w j) = 1 := by
    have h := W160SupportLift.regroup f w (fun _ => 1)
    simpa only [mul_one, hn] using h.symm
  have hw' (j : X) : 0 ≤ W160SupportLift.push f w j := by
    unfold W160SupportLift.push
    apply Finset.sum_nonneg
    intro i hi
    split
    · exact hw i
    · exact le_rfl
  have independent_mass (a : X → Bool)
      (ha : ∀ i j, a i = true → a j = true → ¬W160TenMeaning.rel i j) :
      (∑ j, if a j then W160SupportLift.push f w j else 0) ≤ 2/5 := by
    let I := Finset.univ.filter fun i => 0 < w i ∧ a (f i) = true
    have hi : ∀ x ∈ I, ∀ y ∈ I, ¬adj x y := by
      intro x hx y hy hadj
      obtain ⟨hxw, hxA⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyw, hyA⟩ := (Finset.mem_filter.mp hy).2
      exact ha (f x) (f y) hxA hyA (hom x y hadj hxw hyw)
    let b : X → ℝ := fun j => if a j then 1 else 0
    have eqm : (∑ i ∈ I, w i) = ∑ j, if a j then W160SupportLift.push f w j else 0 := by
      calc
        _ = ∑ i, w i * b (f i) := by
          change (∑ i ∈ Finset.univ.filter _, w i) = _
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hp : 0 < w i
          · cases hb : a (f i) <;> simp [hp, hb, b]
          · have hz : w i = 0 := le_antisymm (le_of_not_gt hp) (hw i)
            simp [hz]
        _ = ∑ j, W160SupportLift.push f w j * b j := W160SupportLift.regroup f w b
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          cases ha' : a j <;> simp [b, ha']
    rw [← eqm]
    exact (hind I hi).le
  obtain ⟨t, ht, hm, he⟩ := target _ hw' hn' independent_mass
  let R : V → V → Prop := fun i j => adj i j ∧ 0 < w i ∧ 0 < w j
  have hR : ∀ i j, R i j → W160TenMeaning.rel (f i) (f j) := by
    intro i j hij
    exact hom i j hij.1 hij.2.1 hij.2.2
  obtain ⟨u, hu, hmu, heu⟩ :=
    W160SupportLift.lift_half f R W160TenMeaning.rel hR w hw t ht hm he
  have same : energy u = W160Interpolation.edge R u u := by
    unfold energy W160Interpolation.edge
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : 0 < w i
    · by_cases hj : 0 < w j
      · simp [R, hi, hj]
      · have zero : u j = 0 := le_antisymm ((hu j).2.trans (le_of_not_gt hj)) (hu j).1
        simp [zero]
    · have zero : u i = 0 := le_antisymm ((hu i).2.trans (le_of_not_gt hi)) (hu i).1
      simp [zero]
  exact mask_of_half w u hu hmu (by rw [same]; linarith only [heu])

end W160TenSupport
