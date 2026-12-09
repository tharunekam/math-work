import SevenFiniteRelabel
import E19TwelveOrbit

namespace E19TwelveOrbit
open E19Seven E19SevenExisting

private theorem models_bounded :
    ∀ rows ∈ independentModels, rows.length = 7 ∧ ∀ mask ∈ rows, mask < 2^13 := by
  decide +kernel

/-- Restore the unsupported point and relabel all thirteen geometric points
to the model, preserving all seven individual line incidences. -/
theorem physical_transport (orig : Nat → Nat → Bool) (last : Nat → Bool)
    (hole : Fin 13) (vacant : addSeventh (signature orig) last hole.val = 0)
    (cols : List Nat) (classification : Classified cols)
    (seen : cols.Perm (((List.range 13).erase hole.val).map (addSeventh (signature orig) last))) :
    ∃ (rows : List Nat) (paint : Nat) (order : List Nat) (f g : Fin 13 → Fin 13),
      E19Packed.good 12 (rows,paint) = true ∧ order.Perm (List.range 7) ∧
      (∀ p, g (f p) = p) ∧ (∀ p, f (g p) = p) ∧
      ∀ i : Fin 7, ∀ p : Fin 13,
        (if i.val < 6 then orig i.val p.val else last p.val) = true ↔
          (order.map (fun j => rows[j]!))[i.val]!.testBit (f p).val = true := by
  obtain ⟨rows, mem, order, perm, eq⟩ := classification
  obtain ⟨paint,valid⟩ := table_for rows mem
  have masks := models_bounded rows mem
  let sorted := order.map fun j => rows[j]!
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
  have hp : hole.val ∈ List.range 13 := List.mem_range.mpr hole.isLt
  have full := (List.perm_cons_erase hp).map (addSeventh (signature orig) last)
  simp only [List.map_cons,vacant] at full
  have aligned : ((List.range 13).map (addSeventh (signature orig) last)).Perm (columnsOf sorted) := by
    rw [show columnsOf sorted = 0 :: cols from eq]
    exact full.trans (seen.symm.cons 0)
  obtain ⟨f,g,left,right,same⟩ := thirteen_incidence_isomorphism orig last sorted size bound aligned
  exact ⟨rows,paint,order,f,g,valid,perm,left,right,same⟩

#print axioms physical_transport
end E19TwelveOrbit
