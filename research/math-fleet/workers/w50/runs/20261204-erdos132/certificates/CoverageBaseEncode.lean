module
public import CoverageCore
public import CoverageRows
public section

namespace Erdos132.Coverage

/-- Upper-triangular edge order for the six edges of the four-site base. -/
@[expose] def fourPosition (k : Fin 6) : Fin 4 × Fin 4 :=
  match k.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | _ => (2,3)

private theorem fourPosition_complete : ∀ i j : Fin 4, i < j →
    ∃ k : Fin 6, edgePos 4 i.val j.val = k.val ∧ fourPosition k = (i,j) := by decide

@[expose] def fourRow (d : Fin 4 → Fin 4 → Fin 4) : Fin 4096 :=
  let f := fun k => d (fourPosition k).1 (fourPosition k).2
  ⟨encodeRow 6 f, encodeRow_lt 6 f⟩

/-- Any colouring restricts to the upper-triangular edges of one enumerated base row. -/
theorem fourRow_edges (d : Fin 4 → Fin 4 → Fin 4) (i j : Fin 4) (h : i < j) :
    packed 4 (fourRow d).val i j = d i j := by
  obtain ⟨k, pos, pair⟩ := fourPosition_complete i j h
  let f := fun k => d (fourPosition k).1 (fourPosition k).2
  change digit (encodeRow 6 f) (edgePos 4 i.val j.val) = d i j
  rw [pos, digit_encodeRow]
  simp only [f,pair]

end Erdos132.Coverage

#print axioms Erdos132.Coverage.fourRow_edges
