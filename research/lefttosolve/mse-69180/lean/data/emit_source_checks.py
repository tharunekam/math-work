"""Partition the two full finite verification obligations without changing their propositions."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

HEADER = '''import ModelCertificate

namespace PerkelCertificate

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Each source face uses only the declared vertices. The occupied index list
is precisely the union of all face lists in the published vZome template. -/
noncomputable def FamilyValid (f : Data.Family) : Prop :=
  f.usedIndices.Nodup ∧
  (∀ j ∈ f.usedIndices, j < f.vertices8.size ∧
    ∃ face ∈ f.faceIndices.toList, j ∈ face) ∧
  (∀ face ∈ f.faceIndices.toList, 3 ≤ face.length ∧ face.Nodup ∧
    ∀ j ∈ face, j ∈ f.usedIndices) ∧
  (∀ j ∈ f.halfScaleVertices, j < f.vertices8.size ∧ j ∉ f.fullScaleVertices) ∧
  (∀ j ∈ f.fullScaleVertices, j < f.vertices8.size) ∧
  Golden.Positive f.unitLength8

noncomputable instance (f : Data.Family) : Decidable (FamilyValid f) := by
  unfold FamilyValid
  infer_instance

/-- The source matrices are genuine proper rotations after division by eight.
The squared row lengths are 64 and their oriented determinant is 512. -/
noncomputable def ProperRotation8 (m : Data.GMat) : Prop :=
  m.r0.dot m.r0 = gint 64 ∧ m.r1.dot m.r1 = gint 64 ∧ m.r2.dot m.r2 = gint 64 ∧
  m.r0.dot m.r1 = Golden.zero ∧ m.r0.dot m.r2 = Golden.zero ∧ m.r1.dot m.r2 = Golden.zero ∧
  m.r0.dot (m.r1.cross m.r2) = gint 512

noncomputable instance (m : Data.GMat) : Decidable (ProperRotation8 m) := by
  unfold ProperRotation8
  infer_instance

noncomputable def CatalogValid : Prop :=
  Data.familyNames.size = 19 ∧ Data.familyNames.toList.Nodup ∧ Data.familyData.size = 19 ∧
  Data.rotations.size = 60 ∧ Data.connector.length = 60 ∧ Data.connector.Nodup ∧
  Data.connectorFaces.size = 62 ∧
  (∀ face ∈ Data.connectorFaces.toList, 3 ≤ face.length ∧ face.Nodup ∧
    ∀ j ∈ face, j < Data.connector.length) ∧
  (∀ j ∈ List.range 60, ∃ face ∈ Data.connectorFaces.toList, j ∈ face) ∧
  (∀ f ∈ Data.familyData.toList, FamilyValid f) ∧
  (∀ m ∈ Data.rotations.toList, ProperRotation8 m)

theorem catalog_valid : CatalogValid := by
  unfold CatalogValid
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

private noncomputable def GraphRow (i : Nat) : Prop :=
  ∀ j ∈ List.range 57, i < j →
    (perkelAdjacent witness.labels[i]! witness.labels[j]! ↔
      ∃ r ∈ witness.rods.toList, r.u = i ∧ r.v = j)

private noncomputable instance (i : Nat) : Decidable (GraphRow i) := by
  unfold GraphRow
  infer_instance
'''


def blocks(prefix, length, width, predicate):
    parts = [(s,min(width,length-s)) for s in range(0,length,width)]
    ranges = [f"(List.range' {s} {w})" for s,w in parts]
    sections = []
    for (s,_), r in zip(parts,ranges):
        sections.append(f'private theorem {prefix}_{s} : ∀ i ∈ {r}, {predicate} i := by decide')
    alts=' | '.join('h'+str(s) for s,_ in parts)
    proof = [f'private theorem {prefix}_all : ∀ i ∈ List.range {length}, {predicate} i := by',
             '  intro i hi',
             '  have hsplit : List.range '+str(length)+' = '+' ++ '.join(ranges)+' := by decide',
             '  rw [hsplit] at hi','  simp only [List.mem_append] at hi',
             '  rcases hi with '+alts]
    proof.extend(f'  · exact {prefix}_{s} i h{s}' for s,_ in parts)
    sections.append('\n'.join(proof))
    return '\n\n'.join(sections)


output = [HEADER, blocks('graphRows', 57, 4, 'GraphRow'),
'''theorem combinatorial_witness : Combinatorial witness := by
  unfold Combinatorial
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, graphRows_all⟩''',
blocks('rodChecks', 171, 8, 'RodCertified witness'),
'''theorem geometryValid_witness : GeometryValid witness := by
  intro j hj
  exact rodCertified_sound (rodChecks_all j hj)

end

end PerkelCertificate''']
(ROOT / 'SourceChecks.lean').write_text('\n\n'.join(output)+'\n')
