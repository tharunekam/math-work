import E128Session82f0.GPathSupport.Maps
import SupportLift

/- Session sess-20261211-2255-82f0. Conditional fourteen-row GPath transfer.
The positive-support preimage argument follows W160's TenSupportHom and
W9061604's VegaDonors. Fiber lifting and bounded-capacity rounding retain
W160/W17 authorship. The original GPath donor is an explicit premise;
this module proves neither that donor certificate nor all-support coverage. -/

set_option autoImplicit false
noncomputable section

namespace E128Session82f0.GPathSupport
open W160VegaRounding
open scoped BigOperators

theorem push_core_mass (k : Fin 14) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (support : ∀ i, 0 < w i → gActive k i = true) :
    (∑ p : Fin 8, w (.inl p)) ≤
      ∑ j, if selected j then W160SupportLift.push (gImage k) w j else 0 := by
  classical
  let c : X → ℝ := fun j => if selected j then 1 else 0
  have hc (p : Fin 8) : w (.inl p) = w (.inl p) * c (gImage k (.inl p)) := by
    by_cases hp : 0 < w (.inl p)
    · simp [c, core_image k p (support _ hp)]
    · have hz : w (.inl p) = 0 := le_antisymm (le_of_not_gt hp) (hw _)
      simp [hz]
  have hn (v : X) : 0 ≤ c v := by
    dsimp [c]
    split <;> norm_num
  calc
    (∑ p : Fin 8, w (.inl p)) =
        ∑ p : Fin 8, w (.inl p) * c (gImage k (.inl p)) :=
      Finset.sum_congr rfl (fun p _ => hc p)
    _ ≤ ∑ i : V, w i * c (gImage k i) := by
      rw [Fintype.sum_sum_type]
      exact le_add_of_nonneg_right
        (Finset.sum_nonneg (fun _ _ => mul_nonneg (hw _) (hn _)))
    _ = ∑ j, W160SupportLift.push (gImage k) w j * c j :=
      W160SupportLift.regroup (gImage k) w c
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      cases hj : selected j <;> simp [c, hj]

/-- The donor premise is the complete original eleven-vertex endpoint.
Only the chosen positive-support container remains an extra source condition. -/
theorem mask_of_gpath_table
    (target : Endpoint) (k : Fin 14) (w : V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hheavy : 1/2 < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → gActive k i = true) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by
  classical
  let f : V → X := gImage k
  have hom : ∀ i j, adj i j → 0 < w i → 0 < w j → rel (f i) (f j) := by
    intro i j hadj hi hj
    exact preserves_edges k i j (support i hi) (support j hj) hadj
  have hn' : (∑ j, W160SupportLift.push f w j) = 1 := by
    have h := W160SupportLift.regroup f w (fun _ => 1)
    simpa only [mul_one, hn] using h.symm
  have hw' (j : X) : 0 ≤ W160SupportLift.push f w j := by
    unfold W160SupportLift.push
    apply Finset.sum_nonneg
    intro i _
    split
    · exact hw i
    · exact le_rfl
  have independent_mass (a : X → Bool)
      (ha : ∀ i j, a i = true → a j = true → ¬ rel i j) :
      (∑ j, if a j then W160SupportLift.push f w j else 0) ≤ 2/5 := by
    let I := Finset.univ.filter fun i => 0 < w i ∧ a (f i) = true
    have hi : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y := by
      intro x hx y hy hadj
      obtain ⟨hxw, hxA⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyw, hyA⟩ := (Finset.mem_filter.mp hy).2
      exact ha (f x) (f y) hxA hyA (hom x y hadj hxw hyw)
    let b : X → ℝ := fun j => if a j then 1 else 0
    have eqm : (∑ i ∈ I, w i) =
        ∑ j, if a j then W160SupportLift.push f w j else 0 := by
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
        _ = ∑ j, W160SupportLift.push f w j * b j :=
          W160SupportLift.regroup f w b
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          cases ha' : a j <;> simp [b, ha']
    rw [← eqm]
    exact (hind I hi).le
  have heavy_push : 1/2 ≤ ∑ j, if selected j then W160SupportLift.push f w j else 0 :=
    (lt_of_lt_of_le hheavy (push_core_mass k w hw support)).le
  obtain ⟨t, ht, hm, he⟩ := endpoint_half target (W160SupportLift.push f w)
    hw' hn' independent_mass heavy_push
  let R : V → V → Prop := fun i j => adj i j ∧ 0 < w i ∧ 0 < w j
  have hR : ∀ i j, R i j → rel (f i) (f j) := by
    intro i j hij
    exact hom i j hij.1 hij.2.1 hij.2.2
  obtain ⟨u, hu, hmu, heu⟩ :=
    W160SupportLift.lift_half f R rel hR w hw t ht hm he
  have same : W160VegaRounding.energy u = W160Interpolation.edge R u u := by
    unfold W160VegaRounding.energy W160Interpolation.edge
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : 0 < w i
    · by_cases hj : 0 < w j
      · simp [R, hi, hj]
      · have zero : u j = 0 :=
          le_antisymm ((hu j).2.trans (le_of_not_gt hj)) (hu j).1
        simp [zero]
    · have zero : u i = 0 := le_antisymm ((hu i).2.trans (le_of_not_gt hi)) (hu i).1
      simp [zero]
  exact W160VegaRounding.mask_of_half w u hu hmu (by rw [same]; linarith only [heu])

end E128Session82f0.GPathSupport
