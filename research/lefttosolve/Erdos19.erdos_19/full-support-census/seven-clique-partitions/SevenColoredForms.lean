import SevenOrbitSound
import SevenColorTables

namespace E19Seven

theorem classified_twelve_coloring (cols : List Nat) (h : Classified cols) :
    ∃ (rows : List Nat) (paint : Nat) (order : List Nat),
      E19Packed.good 12 (rows,paint)=true ∧ order.Perm (List.range 7) ∧
      columnsOf (order.map (fun i => rows[i]!))=cols := by
  obtain ⟨rows,mem,order,perm,eq⟩ := h
  have tables : sevenModels=E19Packed.Seven.models.map Prod.fst := by decide +kernel
  rw [tables] at mem
  obtain ⟨⟨model,paint⟩,verified,same⟩ := List.mem_map.mp mem
  change model=rows at same
  subst model
  exact ⟨rows,paint,order,List.all_eq_true.mp E19Packed.Seven.all_thirteen_colored _ verified,perm,eq⟩

end E19Seven
#print axioms E19Seven.classified_twelve_coloring
