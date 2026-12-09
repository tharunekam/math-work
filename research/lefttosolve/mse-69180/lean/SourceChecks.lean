import ModelCertificate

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


private theorem graphRows_0 : ∀ i ∈ (List.range' 0 4), GraphRow i := by decide

private theorem graphRows_4 : ∀ i ∈ (List.range' 4 4), GraphRow i := by decide

private theorem graphRows_8 : ∀ i ∈ (List.range' 8 4), GraphRow i := by decide

private theorem graphRows_12 : ∀ i ∈ (List.range' 12 4), GraphRow i := by decide

private theorem graphRows_16 : ∀ i ∈ (List.range' 16 4), GraphRow i := by decide

private theorem graphRows_20 : ∀ i ∈ (List.range' 20 4), GraphRow i := by decide

private theorem graphRows_24 : ∀ i ∈ (List.range' 24 4), GraphRow i := by decide

private theorem graphRows_28 : ∀ i ∈ (List.range' 28 4), GraphRow i := by decide

private theorem graphRows_32 : ∀ i ∈ (List.range' 32 4), GraphRow i := by decide

private theorem graphRows_36 : ∀ i ∈ (List.range' 36 4), GraphRow i := by decide

private theorem graphRows_40 : ∀ i ∈ (List.range' 40 4), GraphRow i := by decide

private theorem graphRows_44 : ∀ i ∈ (List.range' 44 4), GraphRow i := by decide

private theorem graphRows_48 : ∀ i ∈ (List.range' 48 4), GraphRow i := by decide

private theorem graphRows_52 : ∀ i ∈ (List.range' 52 4), GraphRow i := by decide

private theorem graphRows_56 : ∀ i ∈ (List.range' 56 1), GraphRow i := by decide

private theorem graphRows_all : ∀ i ∈ List.range 57, GraphRow i := by
  intro i hi
  have hsplit : List.range 57 = (List.range' 0 4) ++ (List.range' 4 4) ++ (List.range' 8 4) ++ (List.range' 12 4) ++ (List.range' 16 4) ++ (List.range' 20 4) ++ (List.range' 24 4) ++ (List.range' 28 4) ++ (List.range' 32 4) ++ (List.range' 36 4) ++ (List.range' 40 4) ++ (List.range' 44 4) ++ (List.range' 48 4) ++ (List.range' 52 4) ++ (List.range' 56 1) := by decide
  rw [hsplit] at hi
  simp only [List.mem_append, or_assoc] at hi
  rcases hi with h0 | h4 | h8 | h12 | h16 | h20 | h24 | h28 | h32 | h36 | h40 | h44 | h48 | h52 | h56
  · exact graphRows_0 i h0
  · exact graphRows_4 i h4
  · exact graphRows_8 i h8
  · exact graphRows_12 i h12
  · exact graphRows_16 i h16
  · exact graphRows_20 i h20
  · exact graphRows_24 i h24
  · exact graphRows_28 i h28
  · exact graphRows_32 i h32
  · exact graphRows_36 i h36
  · exact graphRows_40 i h40
  · exact graphRows_44 i h44
  · exact graphRows_48 i h48
  · exact graphRows_52 i h52
  · exact graphRows_56 i h56

theorem combinatorial_witness : Combinatorial witness := by
  unfold Combinatorial
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, graphRows_all⟩

private theorem rodChecks_0 : ∀ i ∈ (List.range' 0 8), RodCertified witness i := by decide

private theorem rodChecks_8 : ∀ i ∈ (List.range' 8 8), RodCertified witness i := by decide

private theorem rodChecks_16 : ∀ i ∈ (List.range' 16 8), RodCertified witness i := by decide

private theorem rodChecks_24 : ∀ i ∈ (List.range' 24 8), RodCertified witness i := by decide

private theorem rodChecks_32 : ∀ i ∈ (List.range' 32 8), RodCertified witness i := by decide

private theorem rodChecks_40 : ∀ i ∈ (List.range' 40 8), RodCertified witness i := by decide

private theorem rodChecks_48 : ∀ i ∈ (List.range' 48 8), RodCertified witness i := by decide

private theorem rodChecks_56 : ∀ i ∈ (List.range' 56 8), RodCertified witness i := by decide

private theorem rodChecks_64 : ∀ i ∈ (List.range' 64 8), RodCertified witness i := by decide

private theorem rodChecks_72 : ∀ i ∈ (List.range' 72 8), RodCertified witness i := by decide

private theorem rodChecks_80 : ∀ i ∈ (List.range' 80 8), RodCertified witness i := by decide

private theorem rodChecks_88 : ∀ i ∈ (List.range' 88 8), RodCertified witness i := by decide

private theorem rodChecks_96 : ∀ i ∈ (List.range' 96 8), RodCertified witness i := by decide

private theorem rodChecks_104 : ∀ i ∈ (List.range' 104 8), RodCertified witness i := by decide

private theorem rodChecks_112 : ∀ i ∈ (List.range' 112 8), RodCertified witness i := by decide

private theorem rodChecks_120 : ∀ i ∈ (List.range' 120 8), RodCertified witness i := by decide

private theorem rodChecks_128 : ∀ i ∈ (List.range' 128 8), RodCertified witness i := by decide

private theorem rodChecks_136 : ∀ i ∈ (List.range' 136 8), RodCertified witness i := by decide

private theorem rodChecks_144 : ∀ i ∈ (List.range' 144 8), RodCertified witness i := by decide

private theorem rodChecks_152 : ∀ i ∈ (List.range' 152 8), RodCertified witness i := by decide

private theorem rodChecks_160 : ∀ i ∈ (List.range' 160 8), RodCertified witness i := by decide

private theorem rodChecks_168 : ∀ i ∈ (List.range' 168 3), RodCertified witness i := by decide

private theorem rodChecks_all : ∀ i ∈ List.range 171, RodCertified witness i := by
  intro i hi
  have hsplit : List.range 171 = (List.range' 0 8) ++ (List.range' 8 8) ++ (List.range' 16 8) ++ (List.range' 24 8) ++ (List.range' 32 8) ++ (List.range' 40 8) ++ (List.range' 48 8) ++ (List.range' 56 8) ++ (List.range' 64 8) ++ (List.range' 72 8) ++ (List.range' 80 8) ++ (List.range' 88 8) ++ (List.range' 96 8) ++ (List.range' 104 8) ++ (List.range' 112 8) ++ (List.range' 120 8) ++ (List.range' 128 8) ++ (List.range' 136 8) ++ (List.range' 144 8) ++ (List.range' 152 8) ++ (List.range' 160 8) ++ (List.range' 168 3) := by decide
  rw [hsplit] at hi
  simp only [List.mem_append, or_assoc] at hi
  rcases hi with h0 | h8 | h16 | h24 | h32 | h40 | h48 | h56 | h64 | h72 | h80 | h88 | h96 | h104 | h112 | h120 | h128 | h136 | h144 | h152 | h160 | h168
  · exact rodChecks_0 i h0
  · exact rodChecks_8 i h8
  · exact rodChecks_16 i h16
  · exact rodChecks_24 i h24
  · exact rodChecks_32 i h32
  · exact rodChecks_40 i h40
  · exact rodChecks_48 i h48
  · exact rodChecks_56 i h56
  · exact rodChecks_64 i h64
  · exact rodChecks_72 i h72
  · exact rodChecks_80 i h80
  · exact rodChecks_88 i h88
  · exact rodChecks_96 i h96
  · exact rodChecks_104 i h104
  · exact rodChecks_112 i h112
  · exact rodChecks_120 i h120
  · exact rodChecks_128 i h128
  · exact rodChecks_136 i h136
  · exact rodChecks_144 i h144
  · exact rodChecks_152 i h152
  · exact rodChecks_160 i h160
  · exact rodChecks_168 i h168

theorem geometryValid_witness : GeometryValid witness := by
  intro j hj
  exact rodCertified_sound (rodChecks_all j hj)

end

end PerkelCertificate
