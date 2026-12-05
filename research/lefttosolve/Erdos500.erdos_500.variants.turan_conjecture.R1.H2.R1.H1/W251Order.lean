import W251Pullback

/-! # Ordering the slots of a sampled six-vertex hypergraph -/

namespace W251Order

def orderList (σ : Equiv.Perm (Fin 6)) : List ℕ :=
  List.ofFn fun i => (σ i).val

theorem orderList_get (σ : Equiv.Perm (Fin 6)) (i : ℕ) (hi : i < 6) :
    (orderList σ)[i]! = (σ ⟨i,hi⟩).val := by
  have h : i < (orderList σ).length := by simpa [orderList] using hi
  rw [getElem!_pos (orderList σ) i h]
  exact List.getElem_ofFn (f := fun j : Fin 6 => (σ j).val) h

theorem orderList_injective : Function.Injective orderList := by
  intro σ τ h
  ext i
  exact congrFun (List.ofFn_injective h) i

theorem orderList_perm (σ : Equiv.Perm (Fin 6)) : (orderList σ).Perm (List.range 6) := by
  have h := σ.ofFn_comp_perm (fun i : Fin 6 => i.val)
  exact h.trans (by rw [show (List.ofFn fun i : Fin 6 => i.val) = List.range 6 by decide])

theorem all_orderings :
    Finset.univ.image orderList = (List.range 6).permutations.toFinset := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (orderList_perm σ))
  · rw [Finset.card_image_of_injective _ orderList_injective, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin,
      List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
      List.length_permutations, List.length_range]

theorem exists_orderList {p : List ℕ} (hp : p.Perm (List.range 6)) :
    ∃ σ, orderList σ = p := by
  have h : p ∈ (List.range 6).permutations.toFinset :=
    List.mem_toFinset.mpr (List.mem_permutations.mpr hp)
  rw [← all_orderings] at h
  obtain ⟨σ, _, he⟩ := Finset.mem_image.mp h
  exact ⟨σ, he⟩

theorem sum_orderList {A : Type*} [AddCommMonoid A] (w : List ℕ → A) :
    (∑ σ : Equiv.Perm (Fin 6), w (orderList σ)) = ((List.range 6).permutations.map w).sum := by
  classical
  rw [← List.sum_toFinset w (List.nodup_permutations _ List.nodup_range),
    ← all_orderings, Finset.sum_image (orderList_injective.injOn)]

def pattern {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n) :
    Finset (Finset (Fin 6)) :=
  (Finset.univ.powersetCard 3).filter (fun t => t.image s ∈ H)

theorem mem_pattern {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (t : Finset (Fin 6)) : t ∈ pattern H s ↔ t.card = 3 ∧ t.image s ∈ H := by
  simp only [pattern, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

theorem pattern_subset {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n) :
    pattern H s ⊆ Finset.univ.powersetCard 3 :=
  Finset.filter_subset _ _

theorem pattern_avoids {n : ℕ} (H : Finset (Finset (Fin n))) (s : Fin 6 → Fin n)
    (hs : Function.Injective s) (hH : H ⊆ Finset.univ.powersetCard 3)
    (ha : W251Complement.AvoidsZeroThree H) :
    W251Complement.AvoidsZeroThree (pattern H s) := by
  let f : Fin 6 ↪ Fin n := ⟨s,hs⟩
  have heq : pattern H s = W251Pullback.pullback f H := by
    ext t
    rw [mem_pattern, W251Pullback.mem_pullback, Finset.map_eq_image]
    rfl
  rw [heq]
  exact W251Pullback.avoids_pullback f H hH ha

end W251Order
