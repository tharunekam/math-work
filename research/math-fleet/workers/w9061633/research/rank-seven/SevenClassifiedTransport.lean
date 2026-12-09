import SevenFiniteRelabel
import SevenColoredForms

namespace E19Seven

private theorem model_masks_bounded :
    ∀ rows ∈ sevenModels, rows.length = 7 ∧ ∀ mask ∈ rows, mask < 2^13 := by
  decide +kernel

/-- A classified geometry inherits an explicit proper twelve-coloring table and
an actual two-sided bijection between its thirteen points and that table's points. -/
theorem classified_point_transport (orig : Nat → Nat → Bool) (last : Nat → Bool)
    (cols : List Nat) (classification : Classified cols)
    (keys : ((List.range 13).map (addSeventh (signature orig) last)).Perm cols) :
    ∃ (rows : List Nat) (paint : Nat) (order : List Nat) (f g : Fin 13 → Fin 13),
      E19Packed.good 12 (rows,paint) = true ∧ order.Perm (List.range 7) ∧
      (∀ p, g (f p) = p) ∧ (∀ p, f (g p) = p) ∧
      ∀ i : Fin 7, ∀ p : Fin 13,
        (if i.val < 6 then orig i.val p.val else last p.val) = true ↔
          (order.map (fun j => rows[j]!))[i.val]!.testBit (f p).val = true := by
  obtain ⟨rows,member,order,perm,key⟩ := classification
  have tables : sevenModels = E19Packed.Seven.models.map Prod.fst := by decide +kernel
  have model := member
  rw [tables] at model
  obtain ⟨⟨same,paint⟩,verified,h⟩ := List.mem_map.mp model
  change same = rows at h
  subst same
  have masks := model_masks_bounded rows member
  let sorted := order.map (fun j => rows[j]!)
  have size : sorted.length = 7 := by
    simpa only [sorted,List.length_map,List.length_range] using perm.length_eq
  have bound : ∀ m ∈ sorted, m < 2^13 := by
    intro m hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have idx : j < rows.length := by
      rw [masks.1]
      exact List.mem_range.mp (perm.mem_iff.mp hj)
    apply masks.2
    rw [getElem!_pos rows j idx]
    exact List.getElem_mem idx
  have aligned : ((List.range 13).map (addSeventh (signature orig) last)).Perm (columnsOf sorted) := by
    rw [show columnsOf sorted = cols from key]
    exact keys
  obtain ⟨f,g,left,right,same⟩ := thirteen_incidence_isomorphism orig last sorted size bound aligned
  exact ⟨rows,paint,order,f,g,List.all_eq_true.mp E19Packed.Seven.all_thirteen_colored _ verified,
    perm,left,right,same⟩

end E19Seven
#print axioms E19Seven.classified_point_transport
