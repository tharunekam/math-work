import ModelCertificate

namespace PerkelCertificate

noncomputable section

noncomputable def socketOf (r : Data.Rod) (v : Nat) : Nat := if v = r.u then r.socketU else r.socketV

noncomputable def AttachmentAt (j v : Nat) : Prop :=
  let r := witness.rods[j]!
  let face := socketOf r v
  let cap := nodeFace witness v face
  let p := Data.nodeFacePlanes[face]!
  let c := p.2.sub (p.1.dot witness.centers[v]!)
  v < 57 ∧ face < 62 ∧ 3 ≤ cap.length ∧
    Support witness.meshes[j]! cap p.1 c ∧
    Lower (nodeVertices witness v) p.1.neg c.neg ∧
    (∀ x ∈ cap, x ∈ witness.meshes[j]!) ∧
    (∀ x ∈ cap, x ∈ nodeVertices witness v)

noncomputable instance (j v : Nat) : Decidable (AttachmentAt j v) := by unfold AttachmentAt; infer_instance

noncomputable def AttachmentCheck (j : Nat) : Prop :=
  ∀ v ∈ [witness.rods[j]!.u, witness.rods[j]!.v], AttachmentAt j v
noncomputable instance (j : Nat) : Decidable (AttachmentCheck j) := by unfold AttachmentCheck; infer_instance

theorem attachment_at_sound {j v : Nat} (h : AttachmentAt j v) :
    hull witness.meshes[j]! ∩ hull (nodeVertices witness v) =
      hull (nodeFace witness v (socketOf witness.rods[j]! v)) := by
  exact attachment_hulls h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

noncomputable def IncidentRowCheck (row : Nat × Nat × Nat × Nat) : Prop :=
  let (v,i,j,k) := row
  let p := Data.incidentRelativePlanes[k]!
  let c := p.2.sub (p.1.dot witness.centers[v]!)
  v < 57 ∧ i < j ∧ j < 171 ∧ k < Data.incidentRelativePlanes.size ∧
  isEnd witness.rods[i]! v ∧ isEnd witness.rods[j]! v ∧
  Support witness.meshes[i]! (nodeVertices witness v) p.1 c ∧
  Lower witness.meshes[j]! p.1.neg c.neg

noncomputable instance (row : Nat × Nat × Nat × Nat) : Decidable (IncidentRowCheck row) := by
  unfold IncidentRowCheck; infer_instance

noncomputable def IncidentCovered (i j v : Nat) : Prop :=
  ∃ row ∈ Data.incidentRows.toList, row.1 = v ∧ row.2.1 = i ∧ row.2.2.1 = j
noncomputable instance (i j v : Nat) : Decidable (IncidentCovered i j v) := by
  unfold IncidentCovered; infer_instance

noncomputable def IncidentCoverageRow (i : Nat) : Prop :=
  ∀ j ∈ List.range 171, i < j →
    ∀ v ∈ [witness.rods[i]!.u, witness.rods[i]!.v], isEnd witness.rods[j]! v →
      IncidentCovered i j v
noncomputable instance (i : Nat) : Decidable (IncidentCoverageRow i) := by
  unfold IncidentCoverageRow; infer_instance

theorem incident_row_sound {row : Nat × Nat × Nat × Nat} (h : IncidentRowCheck row) :
    hull witness.meshes[row.2.1]! ∩ hull witness.meshes[row.2.2.1]! ⊆
      hull (nodeVertices witness row.1) := by
  exact incident_hulls h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

theorem incident_covered_sound
    (hrows : ∀ row ∈ Data.incidentRows.toList, IncidentRowCheck row)
    {i j v : Nat} (h : IncidentCovered i j v) :
    hull witness.meshes[i]! ∩ hull witness.meshes[j]! ⊆ hull (nodeVertices witness v) := by
  obtain ⟨row, hr, hv, hi, hj⟩ := h
  simpa only [hv,hi,hj] using incident_row_sound (hrows row hr)

theorem incidents_sound
    (hrows : ∀ row ∈ Data.incidentRows.toList, IncidentRowCheck row)
    (hcoverage : ∀ i ∈ List.range 171, IncidentCoverageRow i) :
    ∀ i : Fin 171, ∀ j : Fin 171, i ≠ j →
      ∀ v ∈ [witness.rods[i]!.u,witness.rods[i]!.v], isEnd witness.rods[j]! v →
      hull witness.meshes[i]! ∩ hull witness.meshes[j]! ⊆ hull (nodeVertices witness v) := by
  intro i j hne v hv hjv
  rcases lt_trichotomy i.val j.val with hl | he | hg
  · exact incident_covered_sound hrows
      (hcoverage i (List.mem_range.mpr i.isLt) j (List.mem_range.mpr j.isLt) hl v hv hjv)
  · exact False.elim (hne (Fin.ext he))
  · have hiend : isEnd witness.rods[i]! v := by simpa [isEnd,eq_comm] using hv
    have hjmem : v ∈ [witness.rods[j]!.u,witness.rods[j]!.v] := by
      simpa [isEnd,eq_comm] using hjv
    have hh := incident_covered_sound hrows
      (hcoverage j (List.mem_range.mpr j.isLt) i (List.mem_range.mpr i.isLt) hg v hjmem hiend)
    intro x hx
    exact hh ⟨hx.2, hx.1⟩

end

end PerkelCertificate
