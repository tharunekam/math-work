import RawData

namespace PerkelCertificate

noncomputable section

deriving instance Inhabited for Golden
deriving instance Inhabited for GVec
deriving instance Inhabited for Data.GMat
deriving instance Inhabited for Data.Family
deriving instance Inhabited for Data.Rod

noncomputable def gint (n : ℤ) : Golden := ⟨n, 0⟩
noncomputable def phiPower : Nat → Golden
  | 0 => Golden.one
  | n + 1 => (phiPower n).mul ⟨0, 1⟩

noncomputable def act (m : Data.GMat) (v : GVec) : GVec :=
  ⟨m.r0.dot v, m.r1.dot v, m.r2.dot v⟩

structure Model where
  centers : Array GVec
  labels : Array (Nat × Nat)
  rods : Array Data.Rod
  meshes : Array (List GVec)

noncomputable def witness : Model := ⟨Data.nodeCoords, Data.labels, Data.rods, Data.worldMeshes⟩

/-- Coordinates are in eighths of a vZome export unit throughout. -/
noncomputable def nodeVertices (m : Model) (i : Nat) : List GVec :=
  Data.connector.map (m.centers[i]!.add ·)

noncomputable def nodeFace (m : Model) (i f : Nat) : List GVec :=
  Data.connectorFaces[f]!.map (fun j => m.centers[i]!.add Data.connector[j]!)

noncomputable def objectVertices (m : Model) (i : Nat) : List GVec :=
  if i < 57 then nodeVertices m i else m.meshes[i - 57]!

noncomputable def objectSolid (m : Model) (i : Nat) : Set Point := hull (objectVertices m i)

noncomputable def isEnd (r : Data.Rod) (v : Nat) : Prop := r.u = v ∨ r.v = v
noncomputable instance (r : Data.Rod) (v : Nat) : Decidable (isEnd r v) := inferInstanceAs (Decidable (_ ∨ _))

/-- The pairs permitted to meet are precisely parts joined at a common graph node. -/
noncomputable def related (m : Model) (i j : Nat) : Prop :=
  i = j ∨
  (i < 57 ∧ 57 ≤ j ∧ isEnd m.rods[j - 57]! i) ∨
  (j < 57 ∧ 57 ≤ i ∧ isEnd m.rods[i - 57]! j) ∨
  (57 ≤ i ∧ 57 ≤ j ∧
    (isEnd m.rods[j - 57]! m.rods[i - 57]!.u ∨ isEnd m.rods[j - 57]! m.rods[i - 57]!.v))

noncomputable instance (m : Model) (i j : Nat) : Decidable (related m i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

noncomputable def directedPerkel (a b : Nat × Nat) : Prop :=
  (a.1 + 1) % 3 = b.1 ∧ ((b.2 + 19 - a.2) % 19)^3 % 19 = 2^(6*a.1) % 19
noncomputable def perkelAdjacent (a b : Nat × Nat) : Prop := directedPerkel a b ∨ directedPerkel b a
noncomputable instance (a b : Nat × Nat) : Decidable (directedPerkel a b) := inferInstanceAs (Decidable (_ ∧ _))
noncomputable instance (a b : Nat × Nat) : Decidable (perkelAdjacent a b) := inferInstanceAs (Decidable (_ ∨ _))

noncomputable def Combinatorial (m : Model) : Prop :=
  m.centers.size = 57 ∧ m.labels.size = 57 ∧ m.rods.size = 171 ∧ m.meshes.size = 171 ∧
  m.centers.toList.Nodup ∧ m.labels.toList.Nodup ∧
  (∀ a ∈ m.labels.toList, a.1 < 3 ∧ a.2 < 19) ∧
  (∀ i ∈ List.range 3, ∀ j ∈ List.range 19, (i,j) ∈ m.labels.toList) ∧
  (∀ r ∈ m.rods.toList, r.u < r.v ∧ r.v < 57) ∧
  (m.rods.toList.map (fun r => (r.u,r.v))).Nodup ∧
  (∀ i ∈ List.range 57, ∀ j ∈ List.range 57, i < j →
    (perkelAdjacent m.labels[i]! m.labels[j]! ↔
      ∃ r ∈ m.rods.toList, r.u = i ∧ r.v = j))

noncomputable instance (m : Model) : Decidable (Combinatorial m) := by unfold Combinatorial; infer_instance

/-- Only historical named families, proper catalogue rotations and stock golden lengths. -/
noncomputable def allowedFactor8 (x : Golden) : Prop :=
  ∃ n : Nat, x = (gint 8).mul (phiPower n) ∨ x = (gint 16).mul (phiPower n)

noncomputable def factorCertificate (x : Golden) : Prop :=
  ∃ n ∈ List.range 11, x = (gint 8).mul (phiPower n) ∨ x = (gint 16).mul (phiPower n)
noncomputable instance (x : Golden) : Decidable (factorCertificate x) := by unfold factorCertificate; infer_instance

theorem factorCertificate_sound {x : Golden} (h : factorCertificate x) : allowedFactor8 x := by
  obtain ⟨n, _, hn⟩ := h
  exact ⟨n, hn⟩

noncomputable def translateTwice (f : Data.Family) (reverse : Bool) (i : Nat) : Nat :=
  let t := if i ∈ f.fullScaleVertices then 2 else if i ∈ f.halfScaleVertices then 1 else 0
  if reverse then 2 - t else t

/-- The identity below is the native mesh formula, with denominator eight cleared.
It is 8(world-center) = matrix8*offset8 + 4*t2*displacement8. -/
noncomputable def meshEquation (m : Model) (r : Data.Rod) (source : Nat) (world : GVec) : Prop :=
  let f := Data.familyData[r.family]!
  let t := translateTwice f r.meshReverse source
  GVec.smul (gint 8) (world.sub m.centers[r.u]!) =
    (act Data.rotations[r.meshRotation]! f.vertices8[source]!).add
      (GVec.smul (gint (4 * t)) (m.centers[r.v]!.sub m.centers[r.u]!))

noncomputable instance (m : Model) (r : Data.Rod) (s : Nat) (w : GVec) : Decidable (meshEquation m r s w) := by
  unfold meshEquation; infer_instance

noncomputable def RodBase (m : Model) (j : Nat) : Prop :=
  let r := m.rods[j]!
  let f := Data.familyData[r.family]!
  let d := m.centers[r.v]!.sub m.centers[r.u]!
  let ray := GVec.smul (gint (if r.meshReverse then -1 else 1))
    (act Data.rotations[r.meshRotation]! f.meshPrototype8)
  r.family < 19 ∧ r.nativeRotation < 60 ∧ r.meshRotation < 60 ∧
  (r.nativeSense = 1 ∨ r.nativeSense = -1) ∧
  GVec.smul (gint 512) d =
    GVec.smul ((gint r.nativeSense).mul (r.nativeFactor8.mul f.unitLength8))
      (act Data.rotations[r.nativeRotation]! f.orbitPrototype8) ∧
  d.cross ray = default ∧ Golden.Positive (d.dot ray) ∧
  f.usedIndices.length = m.meshes[j]!.length ∧
  (∀ pair ∈ f.usedIndices.zip m.meshes[j]!, meshEquation m r pair.1 pair.2) ∧
  r.socketU < 62 ∧ r.socketV < 62

noncomputable instance (m : Model) (j : Nat) : Decidable (RodBase m j) := by unfold RodBase; infer_instance

noncomputable def RodCertified (m : Model) (j : Nat) : Prop :=
  RodBase m j ∧ factorCertificate m.rods[j]!.nativeFactor8
noncomputable instance (m : Model) (j : Nat) : Decidable (RodCertified m j) := by unfold RodCertified; infer_instance

noncomputable def RodValid (m : Model) (j : Nat) : Prop :=
  RodBase m j ∧ allowedFactor8 m.rods[j]!.nativeFactor8

theorem rodCertified_sound {m : Model} {j : Nat} (h : RodCertified m j) : RodValid m j :=
  ⟨h.1, factorCertificate_sound h.2⟩

noncomputable def GeometryValid (m : Model) : Prop :=
  ∀ j ∈ List.range 171, RodValid m j

/-- Every nonincident physical piece is disjoint. Shared-node rods meet only at their joint;
each rod attaches to its connector exactly along its named full socket polygon. -/
noncomputable def SolidSafe (m : Model) : Prop :=
  (∀ i : Fin 228, ∀ j : Fin 228, ¬related m i j →
    Disjoint (objectSolid m i) (objectSolid m j)) ∧
  (∀ j : Fin 171, ∀ v ∈ [m.rods[j]!.u, m.rods[j]!.v],
    hull m.meshes[j]! ∩ hull (nodeVertices m v) =
      hull (nodeFace m v (if v = m.rods[j]!.u then m.rods[j]!.socketU else m.rods[j]!.socketV))) ∧
  (∀ i : Fin 171, ∀ j : Fin 171, i ≠ j →
    ∀ v ∈ [m.rods[i]!.u, m.rods[i]!.v], isEnd m.rods[j]! v →
      hull m.meshes[i]! ∩ hull m.meshes[j]! ⊆ hull (nodeVertices m v))

end

end PerkelCertificate
