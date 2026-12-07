import EnumPalette

namespace EFL11.CodeBridge
open EFL11.Cyclic EFL11.PaletteCheck E19Enum

theorem permutation_data (p : List Nat) (good : permutationOK p = true) :
    p.length = 11 ∧ p.toFinset = Finset.range 11 := by
  simp only [permutationOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at good
  have sub : Finset.range 11 ⊆ p.toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (good.2 v (List.mem_range.mpr (Finset.mem_range.mp hv)))
  have lecard : p.toFinset.card ≤ (Finset.range 11).card := by
    simpa only [Finset.card_range,← good.1] using List.toFinset_card_le p
  exact ⟨good.1,(Finset.eq_of_subset_of_card_le sub lecard).symm⟩

theorem permutation_exists (p : List Nat) (good : permutationOK p = true) :
    ∃ e : Point ≃ Point, ∀ x : Point, (e x).val = E19Enum.label p x.val := by
  obtain ⟨len,full⟩ := permutation_data p good
  have mem (x : Point) : E19Enum.label p x.val ∈ p := by
    have hi : x.val < p.length := by simpa only [len] using x.isLt
    simp only [E19Enum.label,List.getElem?_eq_getElem hi,Option.getD_some]
    exact List.getElem_mem hi
  have bounded (x : Point) : E19Enum.label p x.val < 11 := by
    apply Finset.mem_range.mp
    rw [← full]
    exact List.mem_toFinset.mpr (mem x)
  let f : Point → Point := fun v => ⟨E19Enum.label p v.val, bounded v⟩
  have sur : Function.Surjective f := by
    intro y
    have hym : y.val ∈ p := by
      apply List.mem_toFinset.mp
      rw [full]
      exact Finset.mem_range.mpr y.isLt
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hym
    let x : Point := ⟨i, by simpa only [len] using hi⟩
    refine ⟨x, Fin.ext ?_⟩
    change E19Enum.label p i = y.val
    simpa only [E19Enum.label,List.getElem?_eq_getElem hi,Option.getD_some] using he
  exact ⟨Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp sur), fun _ => rfl⟩

#print axioms permutation_exists
end EFL11.CodeBridge
