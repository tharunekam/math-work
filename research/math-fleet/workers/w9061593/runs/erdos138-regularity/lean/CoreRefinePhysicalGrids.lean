module
prelude
public import CorePhysicalProgressionGrid

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Each original cell can be subdivided with its own independently chosen
stride. The composite has exact inverse maps; its physical origin and
stride are those obtained by composing the two arithmetic progressions. -/
@[expose] def CorePhysicalGrid.refine {N : Nat} (P : CorePhysicalGrid N)
    (S : ∀ i, CorePhysicalGrid (P.length i)) : CorePhysicalGrid N := by
  let C := (i : P.Cell) × (S i).Cell
  let size (c : C) := (S c.1).length c.2
  let Site := (c : C) × Fin (size c)
  let Coarse := (i : P.Cell) × Fin (P.length i)
  let nest (z : Site) : Coarse := ⟨z.1.1,(S z.1.1).put ⟨z.1.2,z.2⟩⟩
  let unnest (w : Coarse) : Site :=
    ⟨⟨w.1,((S w.1).get w.2).1⟩,((S w.1).get w.2).2⟩
  have left (w : Coarse) : nest (unnest w)=w := by
    obtain ⟨i,t⟩ := w
    change (⟨i,(S i).put ((S i).get t)⟩ : Coarse)=⟨i,t⟩
    rw [(S i).put_get]
  have right (z : Site) : unnest (nest z)=z := by
    obtain ⟨⟨i,j⟩,t⟩ := z
    change (⟨⟨i,((S i).get ((S i).put ⟨j,t⟩)).1⟩,
      ((S i).get ((S i).put ⟨j,t⟩)).2⟩ : Site)=⟨⟨i,j⟩,t⟩
    rw [(S i).get_put]
  exact { Cell := C, length := size,
          start := fun c => P.start c.1+(S c.1).start c.2*P.stride c.1,
          stride := fun c => (S c.1).stride c.2*P.stride c.1,
          put := fun z => P.put (nest z), get := fun x => unnest (P.get x),
          put_get := fun x => (congrArg P.put (left (P.get x))).trans (P.put_get x),
          get_put := fun z => (congrArg unnest (P.get_put (nest z))).trans (right z),
          value := by
            rintro ⟨i,j⟩ t
            change (P.put ⟨i,(S i).put ⟨j,t⟩⟩).val=_
            rw [P.value i,(S i).value j,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc] }

end E138Regularity.PhysicalProbeSampling
